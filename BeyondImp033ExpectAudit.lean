module

public import BeyondImp033OrderAudit
public import Imp10SampleAudit
public import Imp12BridgeAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Expect

open Finset BeyondImp033Order BaselineAudit

section Order

variable {R α : Type*} [Fintype R] [LinearOrder α] {n : ℕ}

@[expose] public def orderLe (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) (x y : Fin n) : Bool :=
  decide (toLex (sampleKey W u x, x) ≤ toLex (sampleKey W u y, y))

@[expose] public def orderList (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) : List (Fin n) :=
  (List.finRange n).mergeSort (orderLe W u)

public theorem orderList_perm (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (orderList W u).Perm (List.finRange n) :=
  List.mergeSort_perm _ _

public theorem orderList_nodup (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (orderList W u).Nodup :=
  (orderList_perm W u).nodup_iff.2 (List.nodup_finRange n)

public theorem orderList_length (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (orderList W u).length = n := by
  rw [(orderList_perm W u).length_eq, List.length_finRange]

public theorem mem_orderList (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) (x : Fin n) :
    x ∈ orderList W u :=
  (orderList_perm W u).mem_iff.2 (List.mem_finRange x)

public theorem orderList_sorted (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (orderList W u).Pairwise
      fun x y => toLex (sampleKey W u x, x) ≤ toLex (sampleKey W u y, y) := by
  refine (List.pairwise_mergeSort (le := orderLe W u) ?_ ?_ _).imp fun h => of_decide_eq_true h
  · intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    rcases le_total (toLex (sampleKey W u a, a)) (toLex (sampleKey W u b, b)) with h | h
    · simp [orderLe, h]
    · simp [orderLe, h]

public theorem orderList_sorted_key (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (orderList W u).Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y := by
  refine (orderList_sorted W u).imp fun h => ?_
  rcases Prod.Lex.toLex_le_toLex.1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

@[expose] public noncomputable def order (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    Fin n ≃ Fin n :=
  ImproveAudit.listOrder (orderList W u) (orderList_nodup W u) (orderList_length W u)

public theorem order_listing (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) :
    (List.finRange n).map (order W u).symm = orderList W u :=
  ImproveAudit.map_listOrder _ _ _

public theorem orderList_prefix_contiguous (W : R → Fin n → α) {K : ℕ} (u : Fin K → R) (m : ℕ)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < (orderList W u).length)
    (h : prefixWord W u m (orderList W u)[i] = prefixWord W u m (orderList W u)[k]) :
    prefixWord W u m (orderList W u)[j] = prefixWord W u m (orderList W u)[i] := by
  have hs := pairwise_prefixWord W u (orderList_sorted_key W u) m
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hs
  have hle : ∀ a b (ha : a < (orderList W u).length) (hb : b < (orderList W u).length), a ≤ b →
      prefixWord W u m (orderList W u)[a] ≤ prefixWord W u m (orderList W u)[b] := by
    intro a b ha hb hab
    rcases hab.lt_or_eq with hab | rfl
    · exact hs a b ha hb hab
    · exact le_rfl
  have h1 := hle i j (by omega) (by omega) hij
  have h2 := hle j k (by omega) hk hjk
  exact le_antisymm (h ▸ h2) h1

public theorem adjSum_changes_add_one_eq {X β : Type*} [LinearOrder β] [DecidableEq β]
    (p : X → β) :
    ∀ l : List X, l ≠ [] → (l.map p).Pairwise (· ≤ ·) →
      adjSum (fun x y => if p x = p y then 0 else 1) l + 1 = ((l.map p).toFinset.card : ℝ)
  | [] => by simp
  | [a] => by intro _ _; simp
  | a :: b :: t => by
    intro _ hs
    have hs' := List.pairwise_cons.1 hs
    have ih := adjSum_changes_add_one_eq p (b :: t) (List.cons_ne_nil _ _) hs'.2
    have hle : ∀ z ∈ (b :: t).map p, p a ≤ z := by
      simpa only [List.map_cons] using hs'.1
    rw [adjSum_cons_cons, List.map_cons, List.toFinset_cons]
    by_cases hab : p a = p b
    · have hmem : p a ∈ ((b :: t).map p).toFinset := by simp [hab]
      rw [insert_eq_of_mem hmem]
      simp only [hab, ↓reduceIte]
      linarith
    · have hlt : p a < p b := lt_of_le_of_ne (hle (p b) (by simp)) hab
      have hb : ∀ z ∈ (b :: t).map p, p b ≤ z := by
        intro z hz
        simp only [List.map_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.1 hs'.2).1 z hz
      have hnot : p a ∉ ((b :: t).map p).toFinset := by
        intro hm
        have := hb (p a) (List.mem_toFinset.1 hm)
        exact absurd hlt (not_lt.2 this)
      rw [card_insert_of_notMem hnot]
      simp only [hab, ↓reduceIte]
      push_cast
      linarith

public theorem orderList_prefix_boundary_count (W : R → Fin n → α) {K : ℕ} (u : Fin K → R)
    (hn : 0 < n) (m : ℕ) :
    adjSum (chg W u m) (orderList W u) + 1 = prefixCount W u m := by
  have hne : orderList W u ≠ [] := by
    intro h
    have := orderList_length W u
    rw [h] at this
    simp at this
    omega
  have := adjSum_changes_add_one_eq (prefixWord W u m) (orderList W u) hne
    (pairwise_prefixWord W u (orderList_sorted_key W u) m)
  have hset : ((orderList W u).map (prefixWord W u m)).toFinset = univ.image (prefixWord W u m) := by
    ext w
    simp only [List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_orderList W u x, hx⟩⟩
  rw [hset] at this
  exact this

public theorem orderList_variation_le (W : R → Fin n → α) {K : ℕ} (u : Fin K → R)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k) (L : ℕ) :
    variation W (orderList W u) ≤
      (Fintype.card R : ℝ) * prefixCount W u 1 +
        ∑ i ∈ range L, (τ (2 ^ i) * prefixCount W u (2 ^ (i + 1)) +
          badMass W u (τ (2 ^ i)) (2 ^ i)) +
        (n : ℝ) * τ (2 ^ L) + badMass W u (τ (2 ^ L)) (2 ^ L) := by
  have := lexPrefixVariation_le W u (orderList W u) (orderList_nodup W u)
    (orderList_sorted_key W u) τ hτ L
  simpa using this

public inductive View33 (σ : ℕ) where
  | initial
  | search (t : Fin σ)
  | cumulative (t : Fin σ)
  | auxiliary (t : Fin σ)

@[expose] public noncomputable def pair33 (ctx : Section74Context n) (j : ℕ) :
    View33 ctx.σ → Fin n → Fin n → Bool × Bool
  | .initial => fun s x =>
      (BaselineAudit.roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull s x, false)
  | .search t => fun s x =>
      (decide (ctx.kind s + 1 = t.val + 1) &&
          BaselineAudit.roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull s x,
        BaselineAudit.roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x)
  | .cumulative t => fun s x =>
      (BaselineAudit.roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1)) s x,
        false)
  | .auxiliary t => fun s x =>
      pairSymbol ctx.graph {v | ctx.kind v < t.val + 1 - 1} {v | ctx.kind v + 1 = t.val + 1}
        (ctx.radius j) s x

@[expose] public noncomputable def symbol33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    (s x : Fin n) : Fin 4 :=
  sym4 (pair33 ctx j v s x)

@[expose] public noncomputable def orderList33 (ctx : Section74Context n) (j : ℕ)
    (v : View33 ctx.σ) {K : ℕ} (u : Fin K → Fin n) : List (Fin n) :=
  orderList (symbol33 ctx j v) u

@[expose] public noncomputable def order33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    {K : ℕ} (u : Fin K → Fin n) : Fin n ≃ Fin n :=
  order (symbol33 ctx j v) u

public theorem orderList33_nodup (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) {K : ℕ}
    (u : Fin K → Fin n) : (orderList33 ctx j v u).Nodup := orderList_nodup _ u

public theorem orderList33_length (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) {K : ℕ}
    (u : Fin K → Fin n) : (orderList33 ctx j v u).length = n := orderList_length _ u

public theorem order33_listing (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) {K : ℕ}
    (u : Fin K → Fin n) : (List.finRange n).map (order33 ctx j v u).symm = orderList33 ctx j v u :=
  order_listing _ u

public theorem orderList33_prefix_contiguous (ctx : Section74Context n) (j : ℕ)
    (v : View33 ctx.σ) {K : ℕ} (u : Fin K → Fin n) (m : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < (orderList33 ctx j v u).length)
    (h : prefixWord (symbol33 ctx j v) u m (orderList33 ctx j v u)[a] =
      prefixWord (symbol33 ctx j v) u m (orderList33 ctx j v u)[c]) :
    prefixWord (symbol33 ctx j v) u m (orderList33 ctx j v u)[b] =
      prefixWord (symbol33 ctx j v) u m (orderList33 ctx j v u)[a] :=
  orderList_prefix_contiguous _ u m hab hbc hc h

public theorem orderList33_prefix_boundary_count (ctx : Section74Context n) (j : ℕ)
    (v : View33 ctx.σ) {K : ℕ} (u : Fin K → Fin n) (hn : 0 < n) (m : ℕ) :
    adjSum (chg (symbol33 ctx j v) u m) (orderList33 ctx j v u) + 1 =
      prefixCount (symbol33 ctx j v) u m :=
  orderList_prefix_boundary_count _ u hn m

end Order

section Traces

variable {R X : Type*} [Fintype R] [Fintype X] [DecidableEq X]

@[expose] public def pairBits (P : R → X → Bool × Bool) {K k : ℕ} (hk : k ≤ K) (u : Fin K → R)
    (ic : Fin k × Bool) (x : X) : Bool :=
  if ic.2 then (P (u (Fin.castLE hk ic.1)) x).2 else (P (u (Fin.castLE hk ic.1)) x).1

public theorem prefixCount_sym4_le_dualTraces (P : R → X → Bool × Bool) {K k : ℕ} (hk : k ≤ K)
    (u : Fin K → R) (S : Finset (Fin k × Bool))
    (hS : ∀ ic ∉ S, ∀ x, pairBits P hk u ic x = false) :
    prefixCount (fun s x => sym4 (P s x)) u k ≤ (dualTraces univ S (pairBits P hk u)).card := by
  rw [prefixCount_encode P sym4 sym4_injective u hk]
  let g : Finset (Fin k × Bool) → (Fin k → Bool × Bool) :=
    fun T i => (decide ((i, false) ∈ T), decide ((i, true) ∈ T))
  have hw : ∀ x, (Fin.take k hk fun i => P (u i) x) =
      g (S.filter fun ic => pairBits P hk u ic x = true) := by
    intro x
    funext i
    simp only [g, Fin.take_apply, mem_filter]
    have h1 : (P (u (Fin.castLE hk i)) x).1 = decide ((i, false) ∈ S ∧
        pairBits P hk u (i, false) x = true) := by
      by_cases hi : (i, false) ∈ S
      · simp [hi, pairBits]
      · have := hS _ hi x
        simp only [pairBits, Bool.false_eq_true, ↓reduceIte] at this
        simp [hi, this]
    have h2 : (P (u (Fin.castLE hk i)) x).2 = decide ((i, true) ∈ S ∧
        pairBits P hk u (i, true) x = true) := by
      by_cases hi : (i, true) ∈ S
      · simp [hi, pairBits]
      · have := hS _ hi x
        simp only [pairBits, ↓reduceIte] at this
        simp [hi, this]
    rw [← h1, ← h2]
  have hsub : (univ.image fun x => Fin.take k hk fun i => P (u i) x) ⊆
      (dualTraces univ S (pairBits P hk u)).image g := by
    intro w hw'
    obtain ⟨x, -, rfl⟩ := mem_image.1 hw'
    exact mem_image.2 ⟨_, mem_image.2 ⟨x, mem_univ x, rfl⟩, (hw x).symm⟩
  exact (card_le_card hsub).trans card_image_le

public theorem card_le_two_mul {k : ℕ} (S : Finset (Fin k × Bool)) : S.card ≤ 2 * k := by
  have := card_le_univ S
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

public theorem dualTraces_congr {I : Type*} [DecidableEq I] (columns : Finset X) (rows : Finset I)
    {f g : I → X → Bool} (h : ∀ i ∈ rows, ∀ x, f i x = g i x) :
    dualTraces columns rows f = dualTraces columns rows g := by
  unfold dualTraces
  refine image_congr fun x _ => ?_
  exact filter_congr fun i hi => by rw [h i hi x]

end Traces

section OrderTraces

variable {n : ℕ}

public theorem search_prefixCount_le (ctx : Section74Context n) (j : ℕ) (t : Fin ctx.σ) {K k : ℕ}
    (u : Fin K → Fin n) (hk : k ≤ K) :
    prefixCount (symbol33 ctx j (.search t)) u k ≤ 5 * (2 * k + 1) ^ 4 := by
  classical
  set T := t.val + 1
  let S : Finset (Fin k × Bool) := univ.filter fun ic =>
    ic.2 = true ∨ ctx.kind (u (Fin.castLE hk ic.1)) + 1 = T
  let tag : Fin k × Bool → RoundRowFamily := fun ic => if ic.2 then .typed T else .previousFull
  let center : Fin k × Bool → Fin n := fun ic => u (Fin.castLE hk ic.1)
  have h1 := prefixCount_sym4_le_dualTraces (pair33 ctx j (.search t)) hk u S (by
    intro ic hic x
    rcases ic with ⟨i, _ | _⟩
    · simp only [S, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or] at hic
      have hne : ctx.kind (u (Fin.castLE hk i)) ≠ t.val := by omega
      simp [pairBits, pair33, hne]
    · simp [S] at hic)
  have h2 : dualTraces univ S (pairBits (pair33 ctx j (.search t)) hk u) =
      dualTraces univ S (fun ic x => roundBallBit (thresholdGraph ctx.point 1) ctx.kind
        (ctx.radius j) (tag ic) (center ic) x) := by
    apply dualTraces_congr
    intro ic hic x
    rcases ic with ⟨i, _ | _⟩
    · simp only [S, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or] at hic
      simp [pairBits, pair33, T, hic, tag, center, Section74Context.graph]
    · simp [pairBits, pair33, T, tag, center, Section74Context.graph]
  have h3 := BeyondAudit.unitThreshold_restrictedSearch_dualTraces_le ctx.point ctx.kind
    (ctx.radius j) T univ tag center S
    (by
      intro ic _
      rcases ic with ⟨i, _ | _⟩ <;> simp [tag, RoundPathView.families])
    (by
      intro ic hic htag
      rcases ic with ⟨i, _ | _⟩
      · simp only [S, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or] at hic
        exact hic
      · simp [tag] at htag)
  have h4 := card_le_two_mul S
  calc prefixCount (symbol33 ctx j (.search t)) u k
      ≤ (dualTraces univ S (pairBits (pair33 ctx j (.search t)) hk u)).card := h1
    _ ≤ 5 * (S.card + 1) ^ 4 := by rw [h2]; exact h3
    _ ≤ 5 * (2 * k + 1) ^ 4 := by gcongr

public theorem cumulative_prefixCount_le (ctx : Section74Context n) (j : ℕ) (t : Fin ctx.σ)
    {K k : ℕ} (u : Fin K → Fin n) (hk : k ≤ K) :
    prefixCount (symbol33 ctx j (.cumulative t)) u k ≤ 5 * (2 * k + 1) ^ 4 := by
  classical
  set T := t.val + 1
  let S : Finset (Fin k × Bool) := univ.filter fun ic => ic.2 = false
  have h1 := prefixCount_sym4_le_dualTraces (pair33 ctx j (.cumulative t)) hk u S (by
    intro ic hic x
    rcases ic with ⟨i, _ | _⟩
    · simp [S] at hic
    · simp [pairBits, pair33])
  have h4 := card_le_two_mul S
  have h3 : (dualTraces univ S (pairBits (pair33 ctx j (.cumulative t)) hk u)).card ≤
      5 * (S.card + 1) ^ 4 := by
    by_cases hr : 0 < ctx.radius j
    · apply BeyondAudit.dualTraces_card_le_reindex_bound univ S _
        (fun ic => (Sum.inr (u (Fin.castLE hk ic.1)) : Fin n ⊕ Fin n))
        (BeyondAudit.mixedBit (thresholdGraph ctx.point 1) {v | ctx.kind v < T}
          (ctx.radius j - 1).toNat) _
        (BeyondAudit.mixed_dualTraceBound ctx.point _ _ univ)
      intro ic hic x _
      rcases ic with ⟨i, _ | _⟩
      · apply Bool.eq_iff_iff.mpr
        rw [BeyondAudit.mixedBit_inr_iff _ _ hr]
        simp only [pairBits, pair33, Bool.false_eq_true, ↓reduceIte, BeyondAudit.roundBallBit_iff]
        rfl
      · simp [S] at hic
    · refine (BeyondAudit.dualTraces_card_le_one_of_false univ S _ ?_).trans ?_
      · intro ic _ x _
        rcases ic with ⟨i, _ | _⟩
        · simp only [pairBits, pair33, Bool.false_eq_true, ↓reduceIte]
          exact BeyondAudit.roundBallBit_of_nonpos _ _ (not_lt.1 hr) _ _ _
        · simp [pairBits, pair33]
      · have : 1 ≤ (S.card + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
  calc prefixCount (symbol33 ctx j (.cumulative t)) u k
      ≤ (dualTraces univ S (pairBits (pair33 ctx j (.cumulative t)) hk u)).card := h1
    _ ≤ 5 * (S.card + 1) ^ 4 := h3
    _ ≤ 5 * (2 * k + 1) ^ 4 := by gcongr

public theorem initial_prefixCount_le (ctx : Section74Context n) (j : ℕ) {K k : ℕ}
    (u : Fin K → Fin n) (hk : k ≤ K) :
    prefixCount (symbol33 ctx j .initial) u k ≤ 5 * (2 * k + 1) ^ 4 := by
  classical
  let S : Finset (Fin k × Bool) := univ.filter fun ic => ic.2 = false
  have h1 := prefixCount_sym4_le_dualTraces (pair33 ctx j .initial) hk u S (by
    intro ic hic x
    rcases ic with ⟨i, _ | _⟩
    · simp [S] at hic
    · simp [pairBits, pair33])
  have h4 := card_le_two_mul S
  have h3 : (dualTraces univ S (pairBits (pair33 ctx j .initial) hk u)).card ≤
      5 * (S.card + 1) ^ 4 := by
    by_cases hr : 0 < ctx.radius j
    · apply BeyondAudit.dualTraces_card_le_reindex_bound univ S _
        (fun ic => (Sum.inl (u (Fin.castLE hk ic.1)) : Fin n ⊕ Fin n))
        (BeyondAudit.mixedBit (thresholdGraph ctx.point 1) Set.univ (ctx.radius j - 1).toNat) _
        (BeyondAudit.mixed_dualTraceBound ctx.point _ _ univ)
      intro ic hic x _
      rcases ic with ⟨i, _ | _⟩
      · apply Bool.eq_iff_iff.mpr
        rw [BeyondAudit.mixedBit_inl_iff _ _ hr]
        simp only [pairBits, pair33, Bool.false_eq_true, ↓reduceIte, BeyondAudit.roundBallBit_iff,
          Set.mem_univ, true_and]
        rfl
      · simp [S] at hic
    · refine (BeyondAudit.dualTraces_card_le_one_of_false univ S _ ?_).trans ?_
      · intro ic _ x _
        rcases ic with ⟨i, _ | _⟩
        · simp only [pairBits, pair33, Bool.false_eq_true, ↓reduceIte]
          exact BeyondAudit.roundBallBit_of_nonpos _ _ (not_lt.1 hr) _ _ _
        · simp [pairBits, pair33]
      · have : 1 ≤ (S.card + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
  calc prefixCount (symbol33 ctx j .initial) u k
      ≤ (dualTraces univ S (pairBits (pair33 ctx j .initial) hk u)).card := h1
    _ ≤ 5 * (S.card + 1) ^ 4 := h3
    _ ≤ 5 * (2 * k + 1) ^ 4 := by gcongr

end OrderTraces

section Expect

variable {R X α : Type*} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [LinearOrder α]

public theorem prefixWord_eq_iff (W : R → X → α) {K k : ℕ} (hk : k ≤ K) (u : Fin K → R)
    (x y : X) :
    prefixWord W u k x = prefixWord W u k y ↔ ∀ i : Fin K, i.val < k → W (u i) x = W (u i) y := by
  simp only [prefixWord, sampleKey]
  rw [← Fin.ofFn_take_eq_take_ofFn hk, ← Fin.ofFn_take_eq_take_ofFn hk, List.ofFn_inj]
  constructor
  · intro h i hi
    have := congrFun h ⟨i.val, hi⟩
    simpa [Fin.take_apply] using this
  · intro h
    funext i
    simp only [Fin.take_apply]
    exact h _ (by simp)

public theorem card_prefixAgree (W : R → X → α) {K k : ℕ} (hk : k ≤ K) (x y : X) :
    (univ.filter fun u : Fin K → R => prefixWord W u k x = prefixWord W u k y).card =
      (Fintype.card R - colDist W x y) ^ k * Fintype.card R ^ (K - k) := by
  set G := univ.filter fun s : R => W s x = W s y
  have hset : univ.filter (fun u : Fin K → R => prefixWord W u k x = prefixWord W u k y) =
      Fintype.piFinset (fun i : Fin K => if i.val < k then G else univ) := by
    ext u
    rw [mem_filter, Fintype.mem_piFinset, prefixWord_eq_iff W hk]
    simp only [mem_univ, true_and]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_filter.2 ⟨mem_univ _, h i hi⟩
      · exact mem_univ _
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte] at this
      exact (mem_filter.1 this).2
  rw [hset, Fintype.card_piFinset]
  rw [show (∏ i : Fin K, (if i.val < k then G else univ).card) =
      ∏ i : Fin K, (if i.val < k then G.card else Fintype.card R) from
    prod_congr rfl fun i _ => by split_ifs <;> simp]
  rw [prod_ite, prod_const, prod_const]
  have hG : G.card = Fintype.card R - colDist W x y := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun s => W s x = W s y)
    have hGd : G = univ.filter fun s : R => W s x = W s y := rfl
    have hc : colDist W x y = (univ.filter fun s : R => ¬ W s x = W s y).card := rfl
    rw [← hGd, card_univ] at h
    rw [hc]
    omega
  have h1 : (univ.filter fun i : Fin K => i.val < k).card = k := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 : (univ.filter fun i : Fin K => ¬ i.val < k).card = K - k := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin K))) (fun i => i.val < k)
    simp only [card_univ, Fintype.card_fin] at h
    omega
  rw [h1, h2, hG]

public theorem uavg_badMass_eq (W : R → X → α) (hN : 0 < Fintype.card R) {K k : ℕ} (hk : k ≤ K)
    (t : ℝ) :
    ImproveAudit.uavg (fun u : Fin K → R => badMass W u t k) =
      ∑ x, ∑ y, if t < colDist W x y then
        (colDist W x y : ℝ) * (((Fintype.card R : ℝ) - colDist W x y) / Fintype.card R) ^ k
        else 0 := by
  unfold ImproveAudit.uavg badMass
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun y _ => ?_
  have hNr : (0 : ℝ) < Fintype.card R := by exact_mod_cast hN
  have hd : colDist W x y ≤ Fintype.card R := colDist_le W x y
  by_cases ht : t < colDist W x y
  · simp only [ht, and_true, ↓reduceIte]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_prefixAgree W hk x y,
      Fintype.card_fun, Fintype.card_fin]
    push_cast [Nat.cast_sub hd]
    rw [div_pow, ← Nat.sub_add_cancel hk, pow_add, Nat.add_sub_cancel]
    field_simp
  · simp [ht]

public theorem agree_pow_le_exp {N d : ℝ} (hN : 0 < N) (hd : d ≤ N) (k : ℕ) :
    ((N - d) / N) ^ k ≤ Real.exp (-(k * d / N)) := by
  have base : (N - d) / N = -(d / N) + 1 := by field_simp; ring
  have e : -(k * d / N) = k * (-(d / N)) := by ring
  rw [base, e, Real.exp_nat_mul]
  have h0 : 0 ≤ -(d / N) + 1 := by
    have : d / N ≤ 1 := (div_le_one hN).2 hd
    linarith
  exact pow_le_pow_left₀ h0 (Real.add_one_le_exp _) k

public theorem uavg_badMass_le (W : R → X → α) (hN : 0 < Fintype.card R) {K k : ℕ} (hk : k ≤ K)
    (t : ℝ) :
    ImproveAudit.uavg (fun u : Fin K → R => badMass W u t k) ≤
      (Fintype.card X : ℝ) ^ 2 * Fintype.card R * Real.exp (-(k * t / Fintype.card R)) := by
  rw [uavg_badMass_eq W hN hk t]
  have hNr : (0 : ℝ) < Fintype.card R := by exact_mod_cast hN
  have term : ∀ x y, (if t < colDist W x y then
      (colDist W x y : ℝ) * (((Fintype.card R : ℝ) - colDist W x y) / Fintype.card R) ^ k
      else 0) ≤ Fintype.card R * Real.exp (-(k * t / Fintype.card R)) := by
    intro x y
    have hdN : (colDist W x y : ℝ) ≤ Fintype.card R := by exact_mod_cast colDist_le W x y
    have hd0 : (0 : ℝ) ≤ colDist W x y := Nat.cast_nonneg _
    split_ifs with htd
    · have h1 := agree_pow_le_exp hNr hdN k
      have h2 : Real.exp (-(k * (colDist W x y : ℝ) / Fintype.card R)) ≤
          Real.exp (-(k * t / Fintype.card R)) := by
        apply Real.exp_le_exp.2
        have : (k : ℝ) * t ≤ k * colDist W x y :=
          mul_le_mul_of_nonneg_left htd.le (Nat.cast_nonneg _)
        have := div_le_div_of_nonneg_right this hNr.le
        linarith
      have hp : 0 ≤ (((Fintype.card R : ℝ) - colDist W x y) / Fintype.card R) ^ k := by
        apply pow_nonneg; apply div_nonneg <;> linarith
      calc (colDist W x y : ℝ) * (((Fintype.card R : ℝ) - colDist W x y) / Fintype.card R) ^ k
          ≤ Fintype.card R * (((Fintype.card R : ℝ) - colDist W x y) / Fintype.card R) ^ k :=
            mul_le_mul_of_nonneg_right hdN hp
        _ ≤ Fintype.card R * Real.exp (-(k * t / Fintype.card R)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hNr.le
    · positivity
  calc _ ≤ ∑ _x : X, ∑ _y : X, (Fintype.card R : ℝ) * Real.exp (-(k * t / Fintype.card R)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => term x y
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

@[expose] public noncomputable def tau (N k : ℕ) : ℝ := 8 * N * Real.log (N + 2) / k

public theorem tau_nonneg (N k : ℕ) : 0 ≤ tau N k := by
  unfold tau
  have : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  positivity

public theorem exp_tau_mul {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    Real.exp (-(k * tau N k / N)) * ((N : ℝ) + 2) ^ 8 = 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have e : -(k * tau N k / N) = -((8 : ℕ) * Real.log ((N : ℝ) + 2)) := by
    unfold tau; field_simp; push_cast; ring
  rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have : (0 : ℝ) < ((N : ℝ) + 2) ^ 8 := by positivity
  field_simp

public theorem bad31 (W : R → X → α) (hN : 0 < Fintype.card R) {K k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ K) :
    ((Fintype.card R : ℝ) + 2) ^ 8 *
        ImproveAudit.uavg (fun u : Fin K → R => badMass W u (tau (Fintype.card R) k) k) ≤
      (Fintype.card X : ℝ) ^ 2 * Fintype.card R := by
  have h := uavg_badMass_le W hN hk (tau (Fintype.card R) k)
  have hpos : (0 : ℝ) ≤ ((Fintype.card R : ℝ) + 2) ^ 8 := by positivity
  have e := exp_tau_mul hN hk0
  calc _ ≤ ((Fintype.card R : ℝ) + 2) ^ 8 * ((Fintype.card X : ℝ) ^ 2 * Fintype.card R *
        Real.exp (-(k * tau (Fintype.card R) k / Fintype.card R))) :=
        mul_le_mul_of_nonneg_left h hpos
    _ = (Fintype.card X : ℝ) ^ 2 * Fintype.card R *
        (Real.exp (-(k * tau (Fintype.card R) k / Fintype.card R)) *
          ((Fintype.card R : ℝ) + 2) ^ 8) := by ring
    _ = _ := by rw [e, mul_one]

end Expect

section Joint

variable {R X α : Type*} [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [LinearOrder α]

public theorem joint_variation_pointwise {m : ℕ} (W : Fin m → R → X → α) {K : ℕ}
    (u : Fin K → R) (ord : Fin m → List X) (hnd : ∀ j, (ord j).Nodup)
    (hs : ∀ j, (ord j).Pairwise fun x y => sampleKey (W j) u x ≤ sampleKey (W j) u y)
    {L : ℕ} (hL : 2 ^ L ≤ K) {c : ℝ} (hc : 0 ≤ c) (A : ℕ → ℝ)
    (hA : ∀ k, 1 ≤ k → k ≤ K → c * ∑ j, (prefixCount (W j) u k : ℝ) ≤ A k) :
    c * ∑ j, variation (W j) (ord j) ≤
      (Fintype.card R : ℝ) * A 1 +
        ∑ i ∈ range L, tau (Fintype.card R) (2 ^ i) * A (2 ^ (i + 1)) +
        c * m * ((Fintype.card X : ℝ) * tau (Fintype.card R) (2 ^ L)) +
        c * ∑ j, ∑ i ∈ range (L + 1),
          badMass (W j) u (tau (Fintype.card R) (2 ^ i)) (2 ^ i) := by
  set N := Fintype.card R
  set τ := tau N
  have hj := fun j => lexPrefixVariation_le (W j) u (ord j) (hnd j) (hs j) τ (tau_nonneg N) L
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hj j
  have e : ∑ j : Fin m, ((N : ℝ) * prefixCount (W j) u 1 +
        ∑ i ∈ range L, (τ (2 ^ i) * prefixCount (W j) u (2 ^ (i + 1)) +
          badMass (W j) u (τ (2 ^ i)) (2 ^ i)) +
        (Fintype.card X : ℝ) * τ (2 ^ L) + badMass (W j) u (τ (2 ^ L)) (2 ^ L)) =
      (N : ℝ) * ∑ j, (prefixCount (W j) u 1 : ℝ) +
        ∑ i ∈ range L, τ (2 ^ i) * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ) +
        m * ((Fintype.card X : ℝ) * τ (2 ^ L)) +
        ∑ j, ∑ i ∈ range (L + 1), badMass (W j) u (τ (2 ^ i)) (2 ^ i) := by
    simp only [sum_add_distrib, sum_range_succ, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm (s := univ) (t := range L)
      (f := fun j i => τ (2 ^ i) * (prefixCount (W j) u (2 ^ (i + 1)) : ℝ))]
    rw [sum_comm (s := univ) (t := range L)
      (f := fun j i => badMass (W j) u (τ (2 ^ i)) (2 ^ i))]
    simp only [← mul_sum]
    ring
  rw [e] at hsum
  have h1 : c * ∑ j, (prefixCount (W j) u 1 : ℝ) ≤ A 1 :=
    hA 1 le_rfl (le_trans (Nat.one_le_two_pow) hL)
  have h2 : ∀ i ∈ range L, τ (2 ^ i) * (c * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ)) ≤
      τ (2 ^ i) * A (2 ^ (i + 1)) := by
    intro i hi
    have hi' : i + 1 ≤ L := by simp only [mem_range] at hi; omega
    refine mul_le_mul_of_nonneg_left (hA _ Nat.one_le_two_pow ?_) (tau_nonneg N _)
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hi') hL
  have h2s := sum_le_sum h2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  calc c * ∑ j, variation (W j) (ord j)
      ≤ c * ((N : ℝ) * ∑ j, (prefixCount (W j) u 1 : ℝ) +
        ∑ i ∈ range L, τ (2 ^ i) * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ) +
        m * ((Fintype.card X : ℝ) * τ (2 ^ L)) +
        ∑ j, ∑ i ∈ range (L + 1), badMass (W j) u (τ (2 ^ i)) (2 ^ i)) := hmul
    _ = (N : ℝ) * (c * ∑ j, (prefixCount (W j) u 1 : ℝ)) +
        ∑ i ∈ range L, τ (2 ^ i) * (c * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ)) +
        c * m * ((Fintype.card X : ℝ) * τ (2 ^ L)) +
        c * ∑ j, ∑ i ∈ range (L + 1), badMass (W j) u (τ (2 ^ i)) (2 ^ i) := by
      have hr : ∑ i ∈ range L, τ (2 ^ i) * (c * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ)) =
          c * ∑ i ∈ range L, τ (2 ^ i) * ∑ j, (prefixCount (W j) u (2 ^ (i + 1)) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hr]
      ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left h1 hN0
      linarith

public theorem joint_uavg_variation_le {m : ℕ} (W : Fin m → R → X → α) {K : ℕ}
    (ord : (Fin K → R) → Fin m → List X) (hnd : ∀ u j, (ord u j).Nodup)
    (hs : ∀ u j, (ord u j).Pairwise fun x y => sampleKey (W j) u x ≤ sampleKey (W j) u y)
    (hN : 0 < Fintype.card R) {L : ℕ} (hL : 2 ^ L ≤ K) {c : ℝ} (hc : 0 ≤ c) (A : ℕ → ℝ)
    (hA : ∀ u : Fin K → R, ∀ k, 1 ≤ k → k ≤ K → c * ∑ j, (prefixCount (W j) u k : ℝ) ≤ A k) :
    ((Fintype.card R : ℝ) + 2) ^ 8 *
        (c * ImproveAudit.uavg (fun u : Fin K → R => ∑ j, variation (W j) (ord u j))) ≤
      ((Fintype.card R : ℝ) + 2) ^ 8 * ((Fintype.card R : ℝ) * A 1 +
        ∑ i ∈ range L, tau (Fintype.card R) (2 ^ i) * A (2 ^ (i + 1)) +
        c * m * ((Fintype.card X : ℝ) * tau (Fintype.card R) (2 ^ L))) +
      c * m * (L + 1) * ((Fintype.card X : ℝ) ^ 2 * Fintype.card R) := by
  set N := Fintype.card R
  have : Nonempty R := Fintype.card_pos_iff.1 hN
  set C0 : ℝ := (N : ℝ) * A 1 + ∑ i ∈ range L, tau N (2 ^ i) * A (2 ^ (i + 1)) +
    c * m * ((Fintype.card X : ℝ) * tau N (2 ^ L))
  have hpt : ∀ u : Fin K → R, c * ∑ j, variation (W j) (ord u j) ≤
      C0 + c * ∑ j, ∑ i ∈ range (L + 1), badMass (W j) u (tau N (2 ^ i)) (2 ^ i) :=
    fun u => joint_variation_pointwise W u (ord u) (hnd u) (hs u) hL hc A (hA u)
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_mul_left, ImproveAudit.uavg_add, ImproveAudit.uavg_const,
    ImproveAudit.uavg_mul_left, ImproveAudit.uavg_sum] at havg
  simp only [ImproveAudit.uavg_sum] at havg
  have hB : ∀ (j : Fin m) (i : ℕ), i ∈ range (L + 1) → ((N : ℝ) + 2) ^ 8 *
      ImproveAudit.uavg (fun u : Fin K → R => badMass (W j) u (tau N (2 ^ i)) (2 ^ i)) ≤
      (Fintype.card X : ℝ) ^ 2 * N := by
    intro j i hi
    have hi' : i ≤ L := by simp only [mem_range] at hi; omega
    exact bad31 (W j) hN (Nat.two_pow_pos i)
      (le_trans (Nat.pow_le_pow_right (by norm_num) hi') hL)
  have hP : (0 : ℝ) ≤ ((N : ℝ) + 2) ^ 8 := by positivity
  have hBs : ((N : ℝ) + 2) ^ 8 * ∑ j : Fin m, ∑ i ∈ range (L + 1),
      ImproveAudit.uavg (fun u : Fin K → R => badMass (W j) u (tau N (2 ^ i)) (2 ^ i)) ≤
      m * (L + 1) * ((Fintype.card X : ℝ) ^ 2 * N) := by
    rw [mul_sum]
    calc _ ≤ ∑ _j : Fin m, (L + 1 : ℝ) * ((Fintype.card X : ℝ) ^ 2 * N) := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_sum]
          calc _ ≤ ∑ _i ∈ range (L + 1), (Fintype.card X : ℝ) ^ 2 * N :=
                sum_le_sum fun i hi => hB j i hi
            _ = _ := by simp
      _ = _ := by simp; ring
  have := mul_le_mul_of_nonneg_left havg hP
  have hcB := mul_le_mul_of_nonneg_left hBs hc
  rw [ImproveAudit.uavg_sum]
  linarith

@[expose] public def trace30Rhs (n m D k : ℕ) : ℕ :=
  8 * 6 ^ 7 * (m * (D + 1)) * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 +
    2 * k * n

public theorem aux34_explicit {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m : ℕ}
    (hn : 0 < n) {L : ℕ} (hL : 2 ^ L ≤ K) (D : ℕ) :
    ((n : ℝ) + 2) ^ 8 * (((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u))) ≤
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * trace30Rhs n m D 1 +
        ∑ i ∈ range L, tau n (2 ^ i) * trace30Rhs n m D (2 ^ (i + 1)) +
        ((D : ℝ) + 1) * m * ((n : ℝ) * tau n (2 ^ L))) +
      ((D : ℝ) + 1) * m * (L + 1) * ((n : ℝ) ^ 2 * n) := by
  have h := joint_uavg_variation_le (R := Fin n) (X := Fin n)
    (fun j : Fin m => symbol33 ctx j (.auxiliary t))
    (fun u j => orderList33 ctx j (.auxiliary t) u)
    (fun u j => orderList_nodup _ u) (fun u j => orderList_sorted_key _ u)
    (by simpa using hn) hL (c := (D : ℝ) + 1) (by positivity)
    (fun k => (trace30Rhs n m D k : ℝ)) ?_
  · simpa using h
  · intro u k _ hk
    have := trace30_prefixCount_ctx ctx {v | ctx.kind v < t.val + 1 - 1}
      {v | ctx.kind v + 1 = t.val + 1} (m := m) u hk D
    have e : ∀ j : Fin m, prefixCount (symbol33 ctx j (.auxiliary t)) u k =
        prefixCount (fun s x => sym4 (pairSymbol ctx.graph {v | ctx.kind v < t.val + 1 - 1}
          {v | ctx.kind v + 1 = t.val + 1} (ctx.radius j) s x)) u k := fun j => rfl
    simp only [e]
    unfold trace30Rhs
    exact_mod_cast this

public theorem sum_two_pow_pow_le (a : ℕ) (ha : 1 ≤ a) :
    ∀ L : ℕ, ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ a ≤ ((2 : ℝ) ^ L) ^ a
  | 0 => by simp
  | L + 1 => by
    rw [sum_range_succ]
    have ih := sum_two_pow_pow_le a ha L
    have h2 : (2 : ℝ) ≤ 2 ^ a := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hp : (0 : ℝ) ≤ ((2 : ℝ) ^ L) ^ a := by positivity
    calc _ ≤ ((2 : ℝ) ^ L) ^ a + ((2 : ℝ) ^ L) ^ a := by linarith
      _ ≤ 2 ^ a * ((2 : ℝ) ^ L) ^ a := by nlinarith
      _ = ((2 : ℝ) ^ (L + 1)) ^ a := by rw [pow_succ, mul_pow]; ring

public theorem one_le_log_add_two {n : ℕ} (hn : 0 < n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

public theorem tau_trace30_le (n m D i : ℕ) (hm : (m : ℝ) ≤ 5 * ((D : ℝ) + 1)) :
    tau n (2 ^ i) * trace30Rhs n m D (2 ^ (i + 1)) ≤
      8 * n * Real.log ((n : ℝ) + 2) *
        (5 * 4 ^ 7 * (8 * 6 ^ 7) * ((D : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ i) ^ 6 +
          5 * 4 ^ 4 * (6 ^ 8 * 4976640) * ((D : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ i) ^ 3 + 4 * n) := by
  set p : ℝ := (2 : ℝ) ^ i
  set E : ℝ := (D : ℝ) + 1
  have hp : (1 : ℝ) ≤ p := one_le_pow₀ (by norm_num)
  have hE : (0 : ℝ) ≤ E := by positivity
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hℓ : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hq : (2 : ℝ) * p + 1 ≤ 4 * p := by linarith
  have hq0 : (0 : ℝ) ≤ 2 * p + 1 := by linarith
  have hA : (trace30Rhs n m D (2 ^ (i + 1)) : ℝ) ≤
      p * (5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2 * p ^ 6 +
        5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * p ^ 3 + 4 * n) := by
    have e : (trace30Rhs n m D (2 ^ (i + 1)) : ℝ) = 8 * 6 ^ 7 * (m * E) * (2 * p + 1) ^ 7 +
        6 ^ 8 * 4976640 * m * (2 * p + 1) ^ 4 * E ^ 5 + 2 * (2 * p) * n := by
      simp only [trace30Rhs, E, p]
      push_cast
      ring
    rw [e]
    calc _ ≤ 8 * 6 ^ 7 * ((5 * E) * E) * (4 * p) ^ 7 +
          6 ^ 8 * 4976640 * (5 * E) * (4 * p) ^ 4 * E ^ 5 + 2 * (2 * p) * n := by gcongr
      _ = _ := by ring
  have hpos : (0 : ℝ) < p := by linarith
  unfold tau
  push_cast
  calc 8 * (n : ℝ) * Real.log (n + 2) / 2 ^ i * (trace30Rhs n m D (2 ^ (i + 1)) : ℝ)
      ≤ 8 * (n : ℝ) * Real.log (n + 2) / p *
        (p * (5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2 * p ^ 6 +
          5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * p ^ 3 + 4 * n)) := by
        apply mul_le_mul_of_nonneg_left hA
        positivity
    _ = _ := by field_simp

public theorem cube_le_add_two_pow_eight {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * x ≤ (x + 2) ^ 8 := by
  have h1 : x ^ 2 * x ≤ (x + 2) ^ 3 := by nlinarith
  have h2 : (x + 2) ^ 3 ≤ (x + 2) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

public theorem succ_sq_le_four_sq {D : ℝ} (hD : 1 ≤ D) : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith

public theorem aux34 {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u)) ≤
      10 ^ 17 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * ((D : ℝ) + 1) ^ 14 + (n : ℝ) ^ 2 * (L + 1)) := by
  have h := aux34_explicit ctx t (m := m) hn hL D

  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hmr : (m : ℝ) ≤ 5 * (D : ℝ) + 1 := by exact_mod_cast hm
  have hPK : (2 : ℝ) ^ L ≤ (D : ℝ) ^ 2 := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL)
    simpa using this
  have hKP : (D : ℝ) ^ 2 < 2 * (2 : ℝ) ^ L := by
    have : ((D ^ 2 : ℕ) : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL')
    simp only [Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by ring
    rw [e] at this
    linarith
  have hL1 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    simpa using this
  have hℓ : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
  have hE2 : ((D : ℝ) + 1) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := succ_sq_le_four_sq hD1
  have hN3 : (n : ℝ) ^ 2 * n ≤ ((n : ℝ) + 2) ^ 8 := cube_le_add_two_pow_eight (by linarith)
  have eA1 : (trace30Rhs n m D 1 : ℝ) = 8 * 6 ^ 7 * (m * ((D : ℝ) + 1)) * 2 ^ 7 +
      6 ^ 8 * 4976640 * (m * ((D : ℝ) + 1) ^ 5) * 2 ^ 4 + 2 * (n : ℝ) := by
    simp only [trace30Rhs]
    push_cast
    ring
  have eT : ((D : ℝ) + 1) * m * ((n : ℝ) * tau n (2 ^ L)) =
      ((D : ℝ) + 1) * m / (2 : ℝ) ^ L * (8 * (Real.log ((n : ℝ) + 2) * (n : ℝ) ^ 2)) := by
    simp only [tau]
    push_cast
    field_simp
  set U := ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u))
  set N : ℝ := (n : ℝ)
  set E : ℝ := (D : ℝ) + 1
  set ℓ := Real.log (N + 2)
  set P : ℝ := (2 : ℝ) ^ L
  have hE1 : (2 : ℝ) ≤ E := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hmE : (m : ℝ) ≤ 5 * E := by linarith
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hDE : (D : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hPE : P ≤ E ^ 2 := hPK.trans hDE
  have hEm2 : E * m ≤ 5 * E ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmE hE0
    linarith
  have hE14 : (0 : ℝ) ≤ N * E ^ 14 := by positivity
  have e2 : E ^ 2 ≤ E ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e4 : E ^ 4 ≤ E ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e6 : E ^ 6 ≤ E ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)

  have hP8 : (0 : ℝ) < (N + 2) ^ 8 := by positivity
  set C0 : ℝ := N * trace30Rhs n m D 1 +
    ∑ i ∈ range L, tau n (2 ^ i) * trace30Rhs n m D (2 ^ (i + 1)) + E * m * (N * tau n (2 ^ L))
  have hEm : (0 : ℝ) ≤ E * m * (L + 1) := by positivity
  have hstepA : E * U ≤ C0 + E * m * (L + 1) := by
    have hb := mul_le_mul_of_nonneg_left hN3 hEm
    have h' : (N + 2) ^ 8 * (E * U) ≤ (N + 2) ^ 8 * (C0 + E * m * (L + 1)) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left h' hP8

  have hA1 : N * (trace30Rhs n m D 1 : ℝ) ≤
      (640 * (8 * 6 ^ 7) + 80 * (6 ^ 8 * 4976640)) * (N * E ^ 14) + 2 * N ^ 2 := by
    rw [eA1]
    have b1 : (m : ℝ) * E ≤ 5 * E ^ 14 := by linarith
    have b2 : (m : ℝ) * E ^ 5 ≤ 5 * E ^ 14 := by
      have : (m : ℝ) * E ^ 5 ≤ 5 * E * E ^ 5 := mul_le_mul_of_nonneg_right hmE (by positivity)
      linarith
    have c1 := mul_le_mul_of_nonneg_left b1 hN0
    have c2 := mul_le_mul_of_nonneg_left b2 hN0
    linarith
  have hsum : ∑ i ∈ range L, tau n (2 ^ i) * (trace30Rhs n m D (2 ^ (i + 1)) : ℝ) ≤
      ℓ * ((40 * 4 ^ 7 * (8 * 6 ^ 7) + 40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 14) +
        32 * (N ^ 2 * L)) := by
    calc _ ≤ ∑ i ∈ range L, 8 * N * ℓ *
          (5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2 * ((2 : ℝ) ^ i) ^ 6 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * ((2 : ℝ) ^ i) ^ 3 + 4 * N) :=
          sum_le_sum fun i _ => tau_trace30_le n m D i hmE
      _ = 8 * N * ℓ * (5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 6 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 3 +
            4 * N * L) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
      _ ≤ 8 * N * ℓ * (5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2 * E ^ 12 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * E ^ 6 + 4 * N * L) := by
          have g6 := sum_two_pow_pow_le 6 (by norm_num) L
          have g3 := sum_two_pow_pow_le 3 (by norm_num) L
          have p6 : P ^ 6 ≤ E ^ 12 := by
            calc P ^ 6 ≤ (E ^ 2) ^ 6 := pow_le_pow_left₀ (by linarith) hPE 6
              _ = E ^ 12 := by ring
          have p3 : P ^ 3 ≤ E ^ 6 := by
            calc P ^ 3 ≤ (E ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hPE 3
              _ = E ^ 6 := by ring
          have hc : 0 ≤ 8 * N * ℓ := by positivity
          apply mul_le_mul_of_nonneg_left _ hc
          have q6 := mul_le_mul_of_nonneg_left (g6.trans p6)
            (by positivity : (0 : ℝ) ≤ 5 * 4 ^ 7 * (8 * 6 ^ 7) * E ^ 2)
          have q3 := mul_le_mul_of_nonneg_left (g3.trans p3)
            (by positivity : (0 : ℝ) ≤ 5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6)
          linarith
      _ ≤ _ := by
          have e12 : E ^ 12 ≤ E ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have := mul_le_mul_of_nonneg_left e12 (by positivity : (0 : ℝ) ≤ N * ℓ)
          linarith
  have hlast : E * m * (N * tau n (2 ^ L)) ≤ 320 * (ℓ * N ^ 2) := by
    have hEm5 : E * m ≤ 40 * P := by linarith
    have hP0 : (0 : ℝ) < P := by linarith
    rw [eT]
    have : E * m / P ≤ 40 := by rw [div_le_iff₀ hP0]; linarith
    have h8 : 0 ≤ 8 * (ℓ * N ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_right this h8
    linarith
  have hbad : E * m * (L + 1) ≤ 5 * (N * E ^ 14) := by
    have h2 : (L : ℝ) + 1 ≤ E ^ 2 := hL1.trans hPE
    have h3 : E * m * (L + 1) ≤ 5 * E ^ 2 * E ^ 2 :=
      mul_le_mul hEm2 h2 (by linarith) (by positivity)
    have h4 : 1 * E ^ 14 ≤ N * E ^ 14 := mul_le_mul_of_nonneg_right hN1 (by positivity)
    linarith
  have k1 : 1 * (N * E ^ 14) ≤ ℓ * (N * E ^ 14) := mul_le_mul_of_nonneg_right hℓ hE14
  have k2 : 1 * N ^ 2 ≤ ℓ * N ^ 2 := mul_le_mul_of_nonneg_right hℓ (by positivity)
  have k6 : 0 ≤ ℓ * (N ^ 2 * L) := by positivity
  have k7 : 0 ≤ ℓ * (N * E ^ 14) := by positivity
  have k8 : 0 ≤ ℓ * N ^ 2 := by positivity
  have hfin : C0 + E * m * (L + 1) ≤ 10 ^ 17 * ℓ * (N * E ^ 14 + N ^ 2 * (L + 1)) := by
    have hC0 : C0 ≤ (640 * (8 * 6 ^ 7) + 80 * (6 ^ 8 * 4976640)) * (N * E ^ 14) + 2 * N ^ 2 +
        ℓ * ((40 * 4 ^ 7 * (8 * 6 ^ 7) + 40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 14) +
          32 * (N ^ 2 * L)) + 320 * (ℓ * N ^ 2) := by
      simp only [C0]
      linarith
    have r : 10 ^ 17 * ℓ * (N * E ^ 14 + N ^ 2 * (L + 1)) =
        10 ^ 17 * (ℓ * (N * E ^ 14)) + 10 ^ 17 * (ℓ * (N ^ 2 * L)) + 10 ^ 17 * (ℓ * N ^ 2) := by
      ring
    rw [r]
    have r2 : ℓ * ((40 * 4 ^ 7 * (8 * 6 ^ 7) + 40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 14) +
          32 * (N ^ 2 * L)) =
        (40 * 4 ^ 7 * (8 * 6 ^ 7) + 40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (ℓ * (N * E ^ 14)) +
          32 * (ℓ * (N ^ 2 * L)) := by ring
    rw [r2] at hC0
    norm_num at hC0 ⊢
    linarith
  linarith

public theorem tau_quartic_le (n m i : ℕ) (E : ℝ) (hE : 0 ≤ E) (hm : (m : ℝ) ≤ 5 * E) :
    tau n (2 ^ i) * (E * m * (5 * (2 * ((2 ^ (i + 1) : ℕ) : ℝ) + 1) ^ 4)) ≤
      8 * n * Real.log ((n : ℝ) + 2) * (15625 * E ^ 2 * ((2 : ℝ) ^ i) ^ 3) := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by linarith
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hℓ : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have e : (2 : ℝ) * ((2 ^ (i + 1) : ℕ) : ℝ) + 1 = 4 * (2 : ℝ) ^ i + 1 := by push_cast; ring
  rw [e]
  have hq : 4 * (2 : ℝ) ^ i + 1 ≤ 5 * (2 : ℝ) ^ i := by linarith
  have hA : E * m * (5 * (4 * (2 : ℝ) ^ i + 1) ^ 4) ≤
      (2 : ℝ) ^ i * (15625 * E ^ 2 * ((2 : ℝ) ^ i) ^ 3) := by
    calc E * m * (5 * (4 * (2 : ℝ) ^ i + 1) ^ 4) ≤ E * (5 * E) * (5 * (5 * (2 : ℝ) ^ i) ^ 4) := by
          gcongr
      _ = _ := by ring
  unfold tau
  push_cast
  calc 8 * (n : ℝ) * Real.log (n + 2) / 2 ^ i * (E * m * (5 * (4 * (2 : ℝ) ^ i + 1) ^ 4))
      ≤ 8 * (n : ℝ) * Real.log (n + 2) / 2 ^ i *
        ((2 : ℝ) ^ i * (15625 * E ^ 2 * ((2 : ℝ) ^ i) ^ 3)) := by
        apply mul_le_mul_of_nonneg_left hA
        positivity
    _ = _ := by field_simp

public theorem quartic33 {n : ℕ} (ctx : Section74Context n) (v : View33 ctx.σ)
    (hq : ∀ (j : ℕ) {K k : ℕ} (u : Fin K → Fin n), k ≤ K →
      prefixCount (symbol33 ctx j v) u k ≤ 5 * (2 * k + 1) ^ 4)
    {K m D L : ℕ} (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2)
    (hL : 2 ^ L ≤ K) (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j v) (orderList33 ctx j v u)) ≤
      200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 * (L + 1)) := by
  have h := joint_uavg_variation_le (R := Fin n) (X := Fin n)
    (fun j : Fin m => symbol33 ctx j v) (fun u j => orderList33 ctx j v u)
    (fun u j => orderList_nodup _ u) (fun u j => orderList_sorted_key _ u)
    (by simpa using hn) hL (c := (D : ℝ) + 1) (by positivity)
    (fun k => ((D : ℝ) + 1) * m * (5 * (2 * (k : ℝ) + 1) ^ 4)) (by
      intro u k _ hk
      have hb : ∀ j : Fin m, (prefixCount (symbol33 ctx j v) u k : ℝ) ≤ 5 * (2 * (k : ℝ) + 1) ^ 4 :=
        fun j => by exact_mod_cast hq j u hk
      have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hb j
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have hD0 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
      calc ((D : ℝ) + 1) * ∑ j : Fin m, (prefixCount (symbol33 ctx j v) u k : ℝ)
          ≤ ((D : ℝ) + 1) * (m * (5 * (2 * (k : ℝ) + 1) ^ 4)) :=
            mul_le_mul_of_nonneg_left this hD0
        _ = _ := by ring)
  simp only [Fintype.card_fin] at h

  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hmr : (m : ℝ) ≤ 5 * (D : ℝ) + 1 := by exact_mod_cast hm
  have hPK : (2 : ℝ) ^ L ≤ (D : ℝ) ^ 2 := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL)
    simpa using this
  have hKP : (D : ℝ) ^ 2 < 2 * (2 : ℝ) ^ L := by
    have : ((D ^ 2 : ℕ) : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL')
    simp only [Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by ring
    rw [e] at this
    linarith
  have hL1 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    simpa using this
  have hℓ : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
  have hE2 : ((D : ℝ) + 1) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := succ_sq_le_four_sq hD1
  have hN3 : (n : ℝ) ^ 2 * n ≤ ((n : ℝ) + 2) ^ 8 := cube_le_add_two_pow_eight (by linarith)
  have eT : ((D : ℝ) + 1) * m * ((n : ℝ) * tau n (2 ^ L)) =
      ((D : ℝ) + 1) * m / (2 : ℝ) ^ L * (8 * (Real.log ((n : ℝ) + 2) * (n : ℝ) ^ 2)) := by
    simp only [tau]
    push_cast
    field_simp
  have eA1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  set U := ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j v) (orderList33 ctx j v u))
  set N : ℝ := (n : ℝ)
  set E : ℝ := (D : ℝ) + 1
  set ℓ := Real.log (N + 2)
  set P : ℝ := (2 : ℝ) ^ L
  have hE1 : (2 : ℝ) ≤ E := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hmE : (m : ℝ) ≤ 5 * E := by linarith
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hDE : (D : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hPE : P ≤ E ^ 2 := hPK.trans hDE
  have hEm2 : E * m ≤ 5 * E ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmE hE0
    linarith
  have hE8 : (0 : ℝ) ≤ N * E ^ 8 := by positivity
  have e2 : E ^ 2 ≤ E ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e4 : E ^ 4 ≤ E ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP8 : (0 : ℝ) < (N + 2) ^ 8 := by positivity
  set C0 : ℝ := N * (E * m * (5 * (2 * ((1 : ℕ) : ℝ) + 1) ^ 4)) +
    ∑ i ∈ range L, tau n (2 ^ i) * (E * m * (5 * (2 * ((2 ^ (i + 1) : ℕ) : ℝ) + 1) ^ 4)) +
      E * m * (N * tau n (2 ^ L))
  have hEm : (0 : ℝ) ≤ E * m * (L + 1) := by positivity
  have hstepA : E * U ≤ C0 + E * m * (L + 1) := by
    have hb := mul_le_mul_of_nonneg_left hN3 hEm
    have h' : (N + 2) ^ 8 * (E * U) ≤ (N + 2) ^ 8 * (C0 + E * m * (L + 1)) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left h' hP8
  have hA1 : N * (E * m * (5 * (2 * ((1 : ℕ) : ℝ) + 1) ^ 4)) ≤ 2025 * (N * E ^ 8) := by
    have c1 := mul_le_mul_of_nonneg_left (hEm2.trans (by linarith : 5 * E ^ 2 ≤ 5 * E ^ 8)) hN0
    norm_num
    linarith
  have hsum : ∑ i ∈ range L, tau n (2 ^ i) *
      (E * m * (5 * (2 * ((2 ^ (i + 1) : ℕ) : ℝ) + 1) ^ 4)) ≤ ℓ * (125000 * (N * E ^ 8)) := by
    calc _ ≤ ∑ i ∈ range L, 8 * N * ℓ * (15625 * E ^ 2 * ((2 : ℝ) ^ i) ^ 3) :=
          sum_le_sum fun i _ => tau_quartic_le n m i E hE0 hmE
      _ = 8 * N * ℓ * (15625 * E ^ 2 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 3) := by
          rw [← mul_sum, ← mul_sum]
      _ ≤ 8 * N * ℓ * (15625 * E ^ 2 * E ^ 6) := by
          have g3 := sum_two_pow_pow_le 3 (by norm_num) L
          have p3 : P ^ 3 ≤ E ^ 6 := by
            calc P ^ 3 ≤ (E ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hPE 3
              _ = E ^ 6 := by ring
          have hc : 0 ≤ 8 * N * ℓ := by positivity
          apply mul_le_mul_of_nonneg_left _ hc
          exact mul_le_mul_of_nonneg_left (g3.trans p3) (by positivity)
      _ = _ := by ring
  have hlast : E * m * (N * tau n (2 ^ L)) ≤ 320 * (ℓ * N ^ 2) := by
    have hEm5 : E * m ≤ 40 * P := by linarith
    have hP0 : (0 : ℝ) < P := by linarith
    rw [eT]
    have : E * m / P ≤ 40 := by rw [div_le_iff₀ hP0]; linarith
    have h8 : 0 ≤ 8 * (ℓ * N ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_right this h8
    linarith
  have hbad : E * m * (L + 1) ≤ 5 * (N * E ^ 8) := by
    have h2 : (L : ℝ) + 1 ≤ E ^ 2 := hL1.trans hPE
    have h3 : E * m * (L + 1) ≤ 5 * E ^ 2 * E ^ 2 :=
      mul_le_mul hEm2 h2 (by linarith) (by positivity)
    have h4 : 1 * E ^ 8 ≤ N * E ^ 8 := mul_le_mul_of_nonneg_right hN1 (by positivity)
    linarith
  have k1 : 1 * (N * E ^ 8) ≤ ℓ * (N * E ^ 8) := mul_le_mul_of_nonneg_right hℓ hE8
  have k6 : 0 ≤ ℓ * (N ^ 2 * L) := by positivity
  have k8 : 0 ≤ ℓ * N ^ 2 := by positivity
  have hC0 : C0 ≤ 2025 * (N * E ^ 8) + ℓ * (125000 * (N * E ^ 8)) + 320 * (ℓ * N ^ 2) := by
    simp only [C0]
    linarith
  have r : 200000 * ℓ * (N * E ^ 8 + N ^ 2 * (L + 1)) =
      200000 * (ℓ * (N * E ^ 8)) + 200000 * (ℓ * (N ^ 2 * L)) + 200000 * (ℓ * N ^ 2) := by ring
  rw [r]
  linarith

public theorem search33 {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u)) ≤
      200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 * (L + 1)) :=
  quartic33 ctx (.search t) (fun j _ _ u hk => search_prefixCount_le ctx j t u hk)
    hn hD hm hK hL hL'

public theorem cumulative33 {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.cumulative t))
          (orderList33 ctx j (.cumulative t) u)) ≤
      200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 * (L + 1)) :=
  quartic33 ctx (.cumulative t) (fun j _ _ u hk => cumulative_prefixCount_le ctx j t u hk)
    hn hD hm hK hL hL'

public theorem initial33 {n : ℕ} (ctx : Section74Context n) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j .initial) (orderList33 ctx j .initial u)) ≤
      200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 * (L + 1)) :=
  quartic33 ctx .initial (fun j _ _ u hk => initial_prefixCount_le ctx j u hk) hn hD hm hK hL hL'

section Runs

variable {R X : Type*} [Fintype R] [Fintype X] [DecidableEq X]

@[expose] public def bitChanges (f : X → Bool) (l : List X) : ℝ :=
  adjSum (fun x y => if f x = f y then 0 else 1) l

@[expose] public def bitRuns3 (P : R → X → Bool × Bool) (l : List X) : ℝ :=
  ∑ s, ((bitChanges (fun x => (P s x).1) l + 1) + (bitChanges (fun x => (P s x).2) l + 1) +
    (bitChanges (fun x => (P s x).1 || (P s x).2) l + 1))

public theorem bitRuns3_le (P : R → X → Bool × Bool) (l : List X) :
    bitRuns3 P l ≤ 3 * variation (fun s x => sym4 (P s x)) l + 3 * Fintype.card R := by
  rw [variation_eq_sum_rowChanges, mul_sum]
  unfold bitRuns3 bitChanges
  have hpt : ∀ s, (adjSum (fun x y => if (P s x).1 = (P s y).1 then 0 else 1) l + 1) +
      (adjSum (fun x y => if (P s x).2 = (P s y).2 then 0 else 1) l + 1) +
      (adjSum (fun x y => if ((P s x).1 || (P s x).2) = ((P s y).1 || (P s y).2) then 0 else 1)
        l + 1) ≤
      3 * adjSum (fun x y => if sym4 (P s x) = sym4 (P s y) then 0 else 1) l + 3 := by
    intro s
    have h := adjSum_mono (f := fun x y =>
        (if (P s x).1 = (P s y).1 then (0 : ℝ) else 1) +
        (if (P s x).2 = (P s y).2 then 0 else 1) +
        (if ((P s x).1 || (P s x).2) = ((P s y).1 || (P s y).2) then 0 else 1))
      (g := fun x y => 3 * (if sym4 (P s x) = sym4 (P s y) then (0 : ℝ) else 1)) (by
        intro x y
        by_cases hxy : sym4 (P s x) = sym4 (P s y)
        · have := sym4_injective hxy
          simp [this]
        · simp only [hxy, ↓reduceIte]
          split_ifs <;> norm_num) l
    rw [adjSum_add, adjSum_add, adjSum_mul_left] at h
    linarith
  calc _ ≤ ∑ s, (3 * adjSum (fun x y => if sym4 (P s x) = sym4 (P s y) then 0 else 1) l + 3) :=
        sum_le_sum fun s _ => hpt s
    _ = _ := by rw [sum_add_distrib]; simp [card_univ]; ring

end Runs

public theorem bitRuns3_pair33_le {n : ℕ} (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    {K : ℕ} (u : Fin K → Fin n) :
    bitRuns3 (pair33 ctx j v) (orderList33 ctx j v u) ≤
      3 * variation (symbol33 ctx j v) (orderList33 ctx j v u) + 3 * n := by
  have := bitRuns3_le (pair33 ctx j v) (orderList33 ctx j v u)
  simp only [Fintype.card_fin] at this
  exact this

@[expose] public noncomputable def roundRuns33 {n : ℕ} (ctx : Section74Context n) (j : ℕ) {K : ℕ}
    (u : Fin K → Fin n) : ℝ :=
  bitRuns3 (pair33 ctx j .initial) (orderList33 ctx j .initial u) +
    ∑ t : Fin ctx.σ, (bitRuns3 (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
      bitRuns3 (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
      bitRuns3 (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u))

public theorem runs35 {n : ℕ} (ctx : Section74Context n) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, roundRuns33 ctx j u) ≤
      2 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 14 + (n : ℝ) ^ 2 * (L + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set E : ℝ := (D : ℝ) + 1
  set B : ℝ := 10 ^ 17 * Real.log ((n : ℝ) + 2) *
    ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1))
  let V : View33 ctx.σ → (Fin K → Fin n) → ℝ := fun v u =>
    ∑ j : Fin m, variation (symbol33 ctx j v) (orderList33 ctx j v u)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hE1 : (1 : ℝ) ≤ E := by linarith
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ := one_le_log_add_two hn
  have h814 : E ^ 8 ≤ E ^ 14 := pow_le_pow_right₀ hE1 (by norm_num)

  have hq : ∀ (v : View33 ctx.σ), (∀ (j : ℕ) {K k : ℕ} (u : Fin K → Fin n), k ≤ K →
      prefixCount (symbol33 ctx j v) u k ≤ 5 * (2 * k + 1) ^ 4) →
      E * ImproveAudit.uavg (V v) ≤ B := by
    intro v hv
    have h := quartic33 ctx v hv (m := m) hn hD hm hK hL hL'
    have : (n : ℝ) * E ^ 8 ≤ (n : ℝ) * E ^ 14 :=
      mul_le_mul_of_nonneg_left h814 (by positivity)
    have hl0 : 0 ≤ Real.log ((n : ℝ) + 2) := by linarith
    have : 200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) ≤ B := by
      simp only [B]
      have hL0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (L + 1) := by positivity
      have hx : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) := by
        positivity
      have hy : Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) ≤
          Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hl0
      nlinarith
    exact h.trans this
  have hI := hq .initial fun j _ _ u hk => initial_prefixCount_le ctx j u hk
  have hS := fun t => hq (.search t) fun j _ _ u hk => search_prefixCount_le ctx j t u hk
  have hC := fun t => hq (.cumulative t) fun j _ _ u hk => cumulative_prefixCount_le ctx j t u hk
  have hH : ∀ t : Fin ctx.σ, E * ImproveAudit.uavg (V (.auxiliary t)) ≤ B :=
    fun t => aux34 ctx t (m := m) hn hD hm hK hL hL'

  have hpt : ∀ u : Fin K → Fin n, ∑ j : Fin m, roundRuns33 ctx j u ≤
      3 * V .initial u + ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u +
        3 * V (.auxiliary t) u) + m * ((3 + 9 * ctx.σ) * n) := by
    intro u
    have hj : ∀ j : Fin m, roundRuns33 ctx j u ≤
        3 * variation (symbol33 ctx j .initial) (orderList33 ctx j .initial u) +
          ∑ t : Fin ctx.σ,
            (3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
          (3 + 9 * ctx.σ) * n := by
      intro j
      unfold roundRuns33
      have h0 := bitRuns3_pair33_le ctx j .initial u
      have hs : ∑ t : Fin ctx.σ,
          (bitRuns3 (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            bitRuns3 (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            bitRuns3 (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) ≤
          ∑ t : Fin ctx.σ,
            (3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
            ctx.σ * (9 * n) := by
        calc _ ≤ ∑ t : Fin ctx.σ,
            ((3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
            9 * n) := by
              refine sum_le_sum fun t _ => ?_
              have a := bitRuns3_pair33_le ctx j (.search t) u
              have b := bitRuns3_pair33_le ctx j (.cumulative t) u
              have c := bitRuns3_pair33_le ctx j (.auxiliary t) u
              linarith
          _ = _ := by rw [sum_add_distrib]; simp
      linarith
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hj j
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [V, mul_sum, sum_add_distrib]
    have c1 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) := sum_comm
    have c2 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) :=
      sum_comm
    have c3 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
      sum_comm
    rw [c1, c2, c3] at this
    linarith
  have havg := ImproveAudit.uavg_mono hpt
  have hR : ImproveAudit.uavg (fun u : Fin K → Fin n => 3 * V .initial u +
      ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u + 3 * V (.auxiliary t) u) +
        m * ((3 + 9 * ctx.σ) * n)) =
      3 * ImproveAudit.uavg (V .initial) + ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + m * ((3 + 9 * ctx.σ) * n) := by
    rw [ImproveAudit.uavg_add, ImproveAudit.uavg_add, ImproveAudit.uavg_const,
      ImproveAudit.uavg_mul_left (f := V .initial),
      ImproveAudit.uavg_sum (s := (univ : Finset (Fin ctx.σ)))]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [ImproveAudit.uavg_add, ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left,
      ImproveAudit.uavg_mul_left, ImproveAudit.uavg_mul_left]
  rw [hR] at havg
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hEavg := mul_le_mul_of_nonneg_left havg hE0
  have hsumt : E * ∑ t : Fin ctx.σ, (3 * ImproveAudit.uavg (V (.search t)) +
      3 * ImproveAudit.uavg (V (.cumulative t)) + 3 * ImproveAudit.uavg (V (.auxiliary t))) ≤
      ctx.σ * (9 * B) := by
    rw [mul_sum]
    calc _ ≤ ∑ _t : Fin ctx.σ, 9 * B := by
          refine sum_le_sum fun t _ => ?_
          have := hS t; have := hC t; have := hH t
          linarith
      _ = _ := by simp
  have hm' : (m : ℝ) ≤ 5 * E := by
    have : (m : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hm
    linarith
  have hσ0 : (0 : ℝ) ≤ ctx.σ := Nat.cast_nonneg _
  have hconst : E * (m * ((3 + 9 * ctx.σ) * n)) ≤ (3 + 9 * ctx.σ) * B := by
    have h1 : E * m ≤ 5 * E ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm' hE0
      linarith
    have h2 : E ^ 2 ≤ E ^ 14 := pow_le_pow_right₀ hE1 (by norm_num)
    have h3 : (n : ℝ) * (E * m) ≤ 5 * ((n : ℝ) * E ^ 14) := by
      have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 5 * E ^ 2 ≤ 5 * E ^ 14))
        (by positivity : (0 : ℝ) ≤ n)
      linarith
    have h4 : (n : ℝ) * E ^ 14 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 14) := by
      have := mul_le_mul_of_nonneg_right hℓ (by positivity : (0 : ℝ) ≤ (n : ℝ) * E ^ 14)
      linarith
    have h5 : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) ^ 2 * (L + 1)) := by
      have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
      positivity
    have hB : 5 * ((n : ℝ) * E ^ 14) ≤ B := by
      simp only [B]
      nlinarith
    have h6 : 0 ≤ 3 + 9 * (ctx.σ : ℝ) := by positivity
    calc E * (m * ((3 + 9 * ctx.σ) * n)) = (3 + 9 * ctx.σ) * ((n : ℝ) * (E * m)) := by ring
      _ ≤ (3 + 9 * ctx.σ) * (5 * ((n : ℝ) * E ^ 14)) := mul_le_mul_of_nonneg_left h3 h6
      _ ≤ (3 + 9 * ctx.σ) * B := mul_le_mul_of_nonneg_left hB h6
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
    positivity
  have hfin : E * ImproveAudit.uavg (fun u : Fin K → Fin n => ∑ j : Fin m, roundRuns33 ctx j u) ≤
      (6 + 18 * ctx.σ) * B := by
    have e : E * (3 * ImproveAudit.uavg (V .initial) + ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + m * ((3 + 9 * ctx.σ) * n)) =
        3 * (E * ImproveAudit.uavg (V .initial)) + E * ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + E * (m * ((3 + 9 * ctx.σ) * n)) := by ring
    rw [e] at hEavg
    linarith
  have : (6 + 18 * (ctx.σ : ℝ)) * B ≤ 2 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
      ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1)) := by
    simp only [B]
    have hX : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1)) := by
      have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
      positivity
    have r1 : (6 + 18 * (ctx.σ : ℝ)) * (10 ^ 17 * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1))) =
        (6 + 18 * (ctx.σ : ℝ)) * 10 ^ 17 *
          (Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1))) := by ring
    have r2 : 2 * 10 ^ 18 * ((ctx.σ : ℝ) + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1)) =
        2 * 10 ^ 18 * ((ctx.σ : ℝ) + 1) *
          (Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 14 + (n : ℝ) ^ 2 * (L + 1))) := by ring
    rw [r1, r2]
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  linarith

end Joint

end BeyondImp033Expect

#print axioms BeyondImp033Expect.orderList_nodup
#print axioms BeyondImp033Expect.orderList_length
#print axioms BeyondImp033Expect.orderList_sorted
#print axioms BeyondImp033Expect.order_listing
#print axioms BeyondImp033Expect.orderList_prefix_contiguous
#print axioms BeyondImp033Expect.orderList_prefix_boundary_count
#print axioms BeyondImp033Expect.orderList_variation_le
#print axioms BeyondImp033Expect.orderList33_prefix_contiguous
#print axioms BeyondImp033Expect.orderList33_prefix_boundary_count
#print axioms BeyondImp033Expect.order33_listing
#print axioms BeyondImp033Expect.card_prefixAgree
#print axioms BeyondImp033Expect.uavg_badMass_eq
#print axioms BeyondImp033Expect.uavg_badMass_le
#print axioms BeyondImp033Expect.bad31
#print axioms BeyondImp033Expect.prefixCount_sym4_le_dualTraces
#print axioms BeyondImp033Expect.search_prefixCount_le
#print axioms BeyondImp033Expect.cumulative_prefixCount_le
#print axioms BeyondImp033Expect.initial_prefixCount_le
#print axioms BeyondImp033Expect.joint_variation_pointwise
#print axioms BeyondImp033Expect.joint_uavg_variation_le
#print axioms BeyondImp033Expect.aux34_explicit
#print axioms BeyondImp033Expect.aux34
#print axioms BeyondImp033Expect.quartic33
#print axioms BeyondImp033Expect.search33
#print axioms BeyondImp033Expect.cumulative33
#print axioms BeyondImp033Expect.initial33
#print axioms BeyondImp033Expect.bitRuns3_le
#print axioms BeyondImp033Expect.runs35
