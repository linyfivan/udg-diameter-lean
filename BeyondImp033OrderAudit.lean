module

public import BeyondImp033S4Audit

set_option linter.unusedSectionVars false

namespace BeyondImp033Order

open Finset BeyondImp033 BeyondImp033D BeyondImp033S4 BaselineAudit

public theorem auxWord_take {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) {K k : ℕ}
    (u : Fin K → V) (hk : k ≤ K) (x : V) :
    auxWord G M₁ M₂ r (Fin.take k hk u) x = Fin.take k hk (auxWord G M₁ M₂ r u x) := rfl

public theorem sum_prefix_words_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) {K k m : ℕ} (u : Fin K → V) (hk : k ≤ K) (ρ : Fin m → ℤ)
    (hρ : Function.Injective ρ) (columns : Finset V) (D : ℕ) :
    (D + 1) * ∑ j, (columns.image
        (auxWord (thresholdGraph point 1) M₁ M₂ (ρ j) (Fin.take k hk u))).card ≤
      8 * 6 ^ 7 * (m * (D + 1)) * (k + 1) ^ 7 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * columns.card := by
  calc _ ≤ (D + 1) * m * (8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (D + 1) ^ 4) +
        2 * k * columns.card :=
        sum_udg_words_le point M₁ M₂ (Fin.take k hk u) ρ hρ columns D
    _ = _ := by ring

public theorem trace30_of_rounds_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) {K k m : ℕ} (u : Fin K → V) (hk : k ≤ K) (ρ : Fin m → ℤ)
    (hρ : Function.Injective ρ) (columns : Finset V) (D : ℕ) (hm : m ≤ D + 1) :
    (D + 1) * ∑ j, (columns.image
        (auxWord (thresholdGraph point 1) M₁ M₂ (ρ j) (Fin.take k hk u))).card ≤
      6 ^ 8 * 4976640 * ((D + 1) ^ 2 * (k + 1) ^ 7 + (D + 1) ^ 6 * (k + 1) ^ 4) +
        2 * k * columns.card := by
  calc _ ≤ _ := sum_prefix_words_le point M₁ M₂ u hk ρ hρ columns D
    _ ≤ 6 ^ 8 * 4976640 * ((D + 1) * (D + 1)) * (k + 1) ^ 7 +
          6 ^ 8 * 4976640 * (D + 1) * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * columns.card := by
        gcongr
        all_goals norm_num
    _ = _ := by ring

public theorem trace30_ctx {n : ℕ} (ctx : Section74Context n) (M₁ M₂ : Set (Fin n)) {K k m : ℕ}
    (u : Fin K → Fin n) (hk : k ≤ K) (D : ℕ) :
    (D + 1) * ∑ j : Fin m, (univ.image
        (auxWord ctx.graph M₁ M₂ (ctx.radius j) (Fin.take k hk u))).card ≤
      8 * 6 ^ 7 * (m * (D + 1)) * (k + 1) ^ 7 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * n := by
  have hρ : Function.Injective fun j : Fin m => ctx.radius j := by
    intro i j h
    simp only [Section74Context.radius] at h
    exact Fin.ext (by omega)
  have := sum_prefix_words_le ctx.point M₁ M₂ u hk (fun j : Fin m => ctx.radius j) hρ univ D
  simpa [Section74Context.graph] using this

section Adj

variable {X : Type*}

@[expose] public def adjSum (g : X → X → ℝ) : List X → ℝ
  | a :: b :: t => g a b + adjSum g (b :: t)
  | _ => 0

@[simp] public theorem adjSum_nil (g : X → X → ℝ) : adjSum g [] = 0 := rfl

@[simp] public theorem adjSum_single (g : X → X → ℝ) (a : X) : adjSum g [a] = 0 := rfl

@[simp] public theorem adjSum_cons_cons (g : X → X → ℝ) (a b : X) (t : List X) :
    adjSum g (a :: b :: t) = g a b + adjSum g (b :: t) := rfl

public theorem adjSum_mono {f g : X → X → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    ∀ l : List X, adjSum f l ≤ adjSum g l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => by
    simp only [adjSum_cons_cons]
    exact add_le_add (h a b) (adjSum_mono h (b :: t))

public theorem adjSum_nonneg {g : X → X → ℝ} (h : ∀ x y, 0 ≤ g x y) :
    ∀ l : List X, 0 ≤ adjSum g l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: t => by
    simp only [adjSum_cons_cons]
    exact add_nonneg (h a b) (adjSum_nonneg h (b :: t))

public theorem adjSum_add (f g : X → X → ℝ) :
    ∀ l : List X, adjSum (fun x y => f x y + g x y) l = adjSum f l + adjSum g l
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    simp only [adjSum_cons_cons, adjSum_add f g (b :: t)]
    ring

public theorem adjSum_mul_left (c : ℝ) (g : X → X → ℝ) :
    ∀ l : List X, adjSum (fun x y => c * g x y) l = c * adjSum g l
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    simp only [adjSum_cons_cons, adjSum_mul_left c g (b :: t)]
    ring

public theorem adjSum_sum {ι : Type*} (s : Finset ι) (g : ι → X → X → ℝ) :
    ∀ l : List X, adjSum (fun x y => ∑ i ∈ s, g i x y) l = ∑ i ∈ s, adjSum (g i) l
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    simp only [adjSum_cons_cons, adjSum_sum s g (b :: t), sum_add_distrib]

public theorem adjSum_one_le : ∀ l : List X, adjSum (fun _ _ => (1 : ℝ)) l ≤ l.length
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    have := adjSum_one_le (b :: t)
    simp only [adjSum_cons_cons, List.length_cons] at this ⊢
    push_cast at this ⊢
    linarith

public theorem adjSum_le_sum_toFinset [DecidableEq X] [Fintype X] {g : X → X → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) : ∀ l : List X, l.Nodup →
      adjSum g l ≤ ∑ x ∈ l.toFinset, ∑ y, g x y
  | [] => by simp
  | [a] => by
    intro _
    simpa using sum_nonneg fun y _ => hg a y
  | a :: b :: t => by
    intro hnd
    have ha : a ∉ (b :: t).toFinset := by
      simpa using (List.nodup_cons.1 hnd).1
    have ih := adjSum_le_sum_toFinset hg (b :: t) (List.nodup_cons.1 hnd).2
    have hab : g a b ≤ ∑ y, g a y :=
      single_le_sum (fun y _ => hg a y) (mem_univ b)
    rw [adjSum_cons_cons, List.toFinset_cons, sum_insert ha]
    linarith

public theorem adjSum_le_sum_pairs [DecidableEq X] [Fintype X] {g : X → X → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) (l : List X) (hl : l.Nodup) :
    adjSum g l ≤ ∑ x, ∑ y, g x y :=
  (adjSum_le_sum_toFinset hg l hl).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ => sum_nonneg fun y _ => hg x y)

public theorem adjSum_changes_add_one_le {β : Type*} [LinearOrder β] [DecidableEq β]
    (p : X → β) :
    ∀ l : List X, l ≠ [] → (l.map p).Pairwise (· ≤ ·) →
      adjSum (fun x y => if p x = p y then 0 else 1) l + 1 ≤ ((l.map p).toFinset.card : ℝ)
  | [] => by simp
  | [a] => by intro _ _; simp
  | a :: b :: t => by
    intro _ hs
    have hs' := List.pairwise_cons.1 hs
    have ih := adjSum_changes_add_one_le p (b :: t) (List.cons_ne_nil _ _) hs'.2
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

public theorem adjSum_changes_le [Fintype X] {β : Type*} [LinearOrder β] [DecidableEq β]
    (p : X → β)
    (l : List X) (hs : (l.map p).Pairwise (· ≤ ·)) :
    adjSum (fun x y => if p x = p y then 0 else 1) l ≤ ((univ.image p).card : ℝ) := by
  rcases eq_or_ne l [] with rfl | hl
  · simp
  have h1 := adjSum_changes_add_one_le p l hl hs
  have h2 : (l.map p).toFinset.card ≤ (univ.image p).card := by
    refine card_le_card fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact mem_image_of_mem _ (mem_univ x)
  have h2' : ((l.map p).toFinset.card : ℝ) ≤ (univ.image p).card := by exact_mod_cast h2
  linarith

end Adj

section Lex

variable {α : Type*} [LinearOrder α]

public theorem list_nil_le (c : List α) : ([] : List α) ≤ c := by
  rcases c with _ | ⟨a, c⟩
  · exact le_rfl
  · exact le_of_lt (List.Lex.nil : List.Lex (· < ·) [] (a :: c))

public theorem take_le_take_of_lt {a b : List α} (h : a < b) (m : ℕ) : a.take m ≤ b.take m := by
  have h' : List.Lex (· < ·) a b := h
  induction h' generalizing m with
  | nil => simpa using list_nil_le _
  | @cons x l₁ l₂ _ ih =>
    rcases m with _ | m
    · simp
    · simp only [List.take_succ_cons]
      exact List.cons_le_cons x (ih (by assumption) m)
  | @rel x₁ l₁ x₂ l₂ hx =>
    rcases m with _ | m
    · simp
    · simp only [List.take_succ_cons]
      exact le_of_lt (List.Lex.rel hx : List.Lex (· < ·) (x₁ :: l₁.take m) (x₂ :: l₂.take m))

public theorem take_le_take_of_le {a b : List α} (h : a ≤ b) (m : ℕ) : a.take m ≤ b.take m := by
  rcases h.lt_or_eq with h | rfl
  · exact take_le_take_of_lt h m
  · exact le_rfl

end Lex

public theorem level_bound (e : ℕ → Prop) [DecidablePred e] (d : ℝ) (hd : 0 ≤ d)
    (T Z : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) (hZ : ∀ j, 0 ≤ Z j)
    (hstop : ∀ j, ¬ e (j + 1) → (if e j then d else 0) ≤ T j)
    (htail : ∀ j, (if e j then d else 0) ≤ Z j) :
    ∀ L a, (if e a then d else 0) ≤ ∑ i ∈ range L, T (a + i) + Z (a + L) := by
  intro L
  induction L with
  | zero => intro a; simpa using htail a
  | succ L ih =>
    intro a
    rw [sum_range_succ']
    have e1 : ∑ i ∈ range L, T (a + (i + 1)) = ∑ i ∈ range L, T (a + 1 + i) :=
      sum_congr rfl fun i _ => by rw [show a + (i + 1) = a + 1 + i by omega]
    rw [e1, add_zero, show a + (L + 1) = a + 1 + L by omega]
    have hS : 0 ≤ ∑ i ∈ range L, T (a + 1 + i) := sum_nonneg fun i _ => hT _
    by_cases h1 : e (a + 1)
    · have := ih (a + 1)
      simp only [h1, ↓reduceIte] at this
      have hle : (if e a then d else 0) ≤ d := by split_ifs <;> linarith
      linarith [hT a]
    · have := hstop a h1
      linarith [hZ (a + 1 + L)]

section Matrix

variable {R X α : Type*} [Fintype R] [Fintype X] [DecidableEq X] [LinearOrder α]

@[expose] public def sampleKey (W : R → X → α) {K : ℕ} (u : Fin K → R) (x : X) : List α :=
  List.ofFn fun i => W (u i) x

@[expose] public def prefixWord (W : R → X → α) {K : ℕ} (u : Fin K → R) (m : ℕ) (x : X) :
    List α :=
  (sampleKey W u x).take m

@[expose] public def prefixCount (W : R → X → α) {K : ℕ} (u : Fin K → R) (m : ℕ) : ℕ :=
  (univ.image (prefixWord W u m)).card

@[expose] public def colDist (W : R → X → α) (x y : X) : ℕ :=
  (univ.filter fun s => W s x ≠ W s y).card

@[expose] public noncomputable def badMass (W : R → X → α) {K : ℕ} (u : Fin K → R) (t : ℝ)
    (k : ℕ) : ℝ :=
  ∑ x, ∑ y, if prefixWord W u k x = prefixWord W u k y ∧ t < colDist W x y then
    (colDist W x y : ℝ) else 0

@[expose] public def variation (W : R → X → α) (l : List X) : ℝ :=
  adjSum (fun x y => (colDist W x y : ℝ)) l

public theorem colDist_le (W : R → X → α) (x y : X) : colDist W x y ≤ Fintype.card R :=
  card_filter_le _ _

public theorem prefixWord_eq_of_le (W : R → X → α) {K : ℕ} (u : Fin K → R) {m m' : ℕ}
    (hm : m ≤ m') {x y : X} (h : prefixWord W u m' x = prefixWord W u m' y) :
    prefixWord W u m x = prefixWord W u m y := by
  have := congrArg (List.take m) h
  simpa [prefixWord, List.take_take, min_eq_left hm] using this

public theorem pairwise_prefixWord (W : R → X → α) {K : ℕ} (u : Fin K → R) {l : List X}
    (hs : l.Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y) (m : ℕ) :
    (l.map (prefixWord W u m)).Pairwise (· ≤ ·) :=
  List.pairwise_map.2 (hs.imp fun h => take_le_take_of_le h m)

public theorem variation_eq_sum_rowChanges (W : R → X → α) (l : List X) :
    variation W l = ∑ s, adjSum (fun x y => if W s x = W s y then 0 else 1) l := by
  rw [variation, ← adjSum_sum]
  congr 1
  funext x y
  rw [colDist, card_filter]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  by_cases h : W s x = W s y <;> simp [h]

@[expose] public def chg (W : R → X → α) {K : ℕ} (u : Fin K → R) (m : ℕ) (x y : X) : ℝ :=
  if prefixWord W u m x = prefixWord W u m y then 0 else 1

@[expose] public def stopAt (W : R → X → α) {K : ℕ} (u : Fin K → R) (i : ℕ) (x y : X) : ℝ :=
  if prefixWord W u (2 ^ i) x = prefixWord W u (2 ^ i) y ∧
    ¬ prefixWord W u (2 ^ (i + 1)) x = prefixWord W u (2 ^ (i + 1)) y then 1 else 0

@[expose] public def agreeAt (W : R → X → α) {K : ℕ} (u : Fin K → R) (i : ℕ) (x y : X) : ℝ :=
  if prefixWord W u (2 ^ i) x = prefixWord W u (2 ^ i) y then 1 else 0

@[expose] public noncomputable def badPart (W : R → X → α) {K : ℕ} (u : Fin K → R) (t : ℝ)
    (i : ℕ) (x y : X) : ℝ :=
  if prefixWord W u (2 ^ i) x = prefixWord W u (2 ^ i) y ∧ t < colDist W x y then
    (colDist W x y : ℝ) else 0

public theorem badPart_nonneg (W : R → X → α) {K : ℕ} (u : Fin K → R) (t : ℝ) (i : ℕ)
    (x y : X) : 0 ≤ badPart W u t i x y := by
  unfold badPart; split_ifs <;> positivity

public theorem stopAt_nonneg (W : R → X → α) {K : ℕ} (u : Fin K → R) (i : ℕ) (x y : X) :
    0 ≤ stopAt W u i x y := by
  unfold stopAt; split_ifs <;> norm_num

public theorem agreeAt_nonneg (W : R → X → α) {K : ℕ} (u : Fin K → R) (i : ℕ) (x y : X) :
    0 ≤ agreeAt W u i x y := by
  unfold agreeAt; split_ifs <;> norm_num

public theorem colDist_le_levels (W : R → X → α) {K : ℕ} (u : Fin K → R) (τ : ℕ → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (L : ℕ) (x y : X) :
    (colDist W x y : ℝ) ≤ (Fintype.card R : ℝ) * chg W u 1 x y +
      ∑ i ∈ range L, (τ (2 ^ i) * stopAt W u i x y + badPart W u (τ (2 ^ i)) i x y) +
        (τ (2 ^ L) * agreeAt W u L x y + badPart W u (τ (2 ^ L)) L x y) := by
  have hd : (0 : ℝ) ≤ colDist W x y := Nat.cast_nonneg _
  have hdN : (colDist W x y : ℝ) ≤ Fintype.card R := by exact_mod_cast colDist_le W x y
  have hlev := level_bound (fun j => prefixWord W u (2 ^ j) x = prefixWord W u (2 ^ j) y)
    (colDist W x y) hd (fun j => τ (2 ^ j) * stopAt W u j x y + badPart W u (τ (2 ^ j)) j x y)
    (fun j => τ (2 ^ j) * agreeAt W u j x y + badPart W u (τ (2 ^ j)) j x y)
    (fun j => add_nonneg (mul_nonneg (hτ _) (stopAt_nonneg W u j x y)) (badPart_nonneg W u _ j x y))
    (fun j => add_nonneg (mul_nonneg (hτ _) (agreeAt_nonneg W u j x y))
      (badPart_nonneg W u _ j x y))
    (by
      intro j h
      simp only [stopAt, badPart]
      by_cases hj : prefixWord W u (2 ^ j) x = prefixWord W u (2 ^ j) y
      · by_cases ht : τ (2 ^ j) < colDist W x y
        · simp only [hj, h, ht, not_false_eq_true, and_self, ↓reduceIte, mul_one]
          linarith [hτ (2 ^ j)]
        · simp only [hj, h, ht, not_false_eq_true, and_self, and_false, ↓reduceIte, mul_one,
            add_zero]
          linarith
      · simp only [hj, ↓reduceIte, false_and, mul_zero, add_zero, le_refl])
    (by
      intro j
      simp only [agreeAt, badPart]
      by_cases hj : prefixWord W u (2 ^ j) x = prefixWord W u (2 ^ j) y
      · by_cases ht : τ (2 ^ j) < colDist W x y
        · simp only [hj, ht, and_self, ↓reduceIte, mul_one]
          linarith [hτ (2 ^ j)]
        · simp only [hj, ht, and_false, ↓reduceIte, mul_one, add_zero]
          linarith
      · simp only [hj, ↓reduceIte, false_and, mul_zero, add_zero, le_refl])
    L 0
  simp only [zero_add, pow_zero] at hlev
  have hsplit : (colDist W x y : ℝ) ≤ (Fintype.card R : ℝ) * chg W u 1 x y +
      (if prefixWord W u 1 x = prefixWord W u 1 y then (colDist W x y : ℝ) else 0) := by
    simp only [chg]
    split_ifs <;> linarith
  linarith

public theorem lexPrefixVariation_le (W : R → X → α) {K : ℕ} (u : Fin K → R) (l : List X)
    (hnd : l.Nodup) (hs : l.Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k) (L : ℕ) :
    variation W l ≤
      (Fintype.card R : ℝ) * prefixCount W u 1 +
        ∑ i ∈ range L, (τ (2 ^ i) * prefixCount W u (2 ^ (i + 1)) +
          badMass W u (τ (2 ^ i)) (2 ^ i)) +
        (Fintype.card X : ℝ) * τ (2 ^ L) + badMass W u (τ (2 ^ L)) (2 ^ L) := by
  have step1 := adjSum_mono (colDist_le_levels W u τ hτ L) l
  simp only [adjSum_add, adjSum_mul_left, adjSum_sum] at step1

  have h0 : adjSum (chg W u 1) l ≤ prefixCount W u 1 :=
    adjSum_changes_le (prefixWord W u 1) l (pairwise_prefixWord W u hs 1)
  have h1 : ∀ i, adjSum (stopAt W u i) l ≤ prefixCount W u (2 ^ (i + 1)) := by
    intro i
    refine le_trans (adjSum_mono ?_ l)
      (adjSum_changes_le (prefixWord W u (2 ^ (i + 1))) l (pairwise_prefixWord W u hs _))
    intro x y
    simp only [stopAt]
    split_ifs <;> simp_all
  have h2 : adjSum (agreeAt W u L) l ≤ Fintype.card X := by
    refine le_trans (adjSum_mono (g := fun _ _ => (1 : ℝ)) ?_ l)
      ((adjSum_one_le l).trans (by exact_mod_cast hnd.length_le_card))
    intro x y
    simp only [agreeAt]
    split_ifs <;> norm_num
  have hB : ∀ i, adjSum (badPart W u (τ (2 ^ i)) i) l ≤ badMass W u (τ (2 ^ i)) (2 ^ i) :=
    fun i => adjSum_le_sum_pairs (badPart_nonneg W u _ i) l hnd
  have hsum : ∑ i ∈ range L, (τ (2 ^ i) * adjSum (stopAt W u i) l +
      adjSum (badPart W u (τ (2 ^ i)) i) l) ≤
      ∑ i ∈ range L, (τ (2 ^ i) * prefixCount W u (2 ^ (i + 1)) +
        badMass W u (τ (2 ^ i)) (2 ^ i)) :=
    sum_le_sum fun i _ => add_le_add (mul_le_mul_of_nonneg_left (h1 i) (hτ _)) (hB i)
  have hN : (Fintype.card R : ℝ) * adjSum (chg W u 1) l ≤
      (Fintype.card R : ℝ) * prefixCount W u 1 :=
    mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  have hL : τ (2 ^ L) * adjSum (agreeAt W u L) l ≤ τ (2 ^ L) * Fintype.card X :=
    mul_le_mul_of_nonneg_left h2 (hτ _)
  have hBL := hB L
  unfold variation
  linarith

public theorem exists_sorted_order (W : R → X → α) {K : ℕ} (u : Fin K → R) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l) ∧
      l.Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y := by
  let le : X → X → Bool := fun x y => decide (sampleKey W u x ≤ sampleKey W u y)
  refine ⟨(univ : Finset X).toList.mergeSort le, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm _ le).nodup_iff.2 (nodup_toList _)
  · intro x
    exact (List.mergeSort_perm _ le).mem_iff.2 (mem_toList.2 (mem_univ x))
  · refine (List.pairwise_mergeSort (le := le) ?_ ?_ _).imp fun h => of_decide_eq_true h
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    · intro a b
      rcases le_total (sampleKey W u a) (sampleKey W u b) with h | h
      · simp [le, h]
      · simp [le, h]

public theorem lexPrefixVariation_le_of_tiebreak [LinearOrder X] (W : R → X → α) {K : ℕ}
    (u : Fin K → R) (l : List X) (hnd : l.Nodup)
    (hs : l.Pairwise fun x y => toLex (sampleKey W u x, x) ≤ toLex (sampleKey W u y, y))
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k) (L : ℕ) :
    variation W l ≤
      (Fintype.card R : ℝ) * prefixCount W u 1 +
        ∑ i ∈ range L, (τ (2 ^ i) * prefixCount W u (2 ^ (i + 1)) +
          badMass W u (τ (2 ^ i)) (2 ^ i)) +
        (Fintype.card X : ℝ) * τ (2 ^ L) + badMass W u (τ (2 ^ L)) (2 ^ L) := by
  refine lexPrefixVariation_le W u l hnd (hs.imp fun h => ?_) τ hτ L
  rcases Prod.Lex.toLex_le_toLex.1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

public theorem prefixCount_encode {β : Type*} [DecidableEq β] (P : R → X → β) (enc : β → α)
    (henc : Function.Injective enc) {K k : ℕ} (u : Fin K → R) (hk : k ≤ K) :
    prefixCount (fun s x => enc (P s x)) u k =
      (univ.image fun x => Fin.take k hk fun i => P (u i) x).card := by
  have hw : prefixWord (fun s x => enc (P s x)) u k =
      (fun g : Fin k → β => List.ofFn fun i => enc (g i)) ∘
        (fun x => Fin.take k hk fun i => P (u i) x) := by
    funext x
    simp only [prefixWord, sampleKey, Function.comp_apply]
    rw [← Fin.ofFn_take_eq_take_ofFn hk]
    rfl
  have hinj : Function.Injective fun g : Fin k → β => List.ofFn fun i => enc (g i) := by
    intro g g' h
    funext i
    exact henc (congrFun (List.ofFn_injective h) i)
  rw [prefixCount, hw, ← image_image, card_image_of_injective _ hinj]

end Matrix

@[expose] public def sym4 (p : Bool × Bool) : Fin 4 :=
  ⟨2 * p.1.toNat + p.2.toNat, by cases p.1 <;> cases p.2 <;> simp⟩

public theorem sym4_injective : Function.Injective sym4 := by
  intro a b h
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    simp_all [sym4, Fin.ext_iff]

@[expose] public noncomputable def pairSymbol {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V)
    (r : ℤ) (s x : V) : Bool × Bool :=
  auxWord G M₁ M₂ r (fun _ : Fin 1 => s) x 0

public theorem auxWord_eq_pairSymbol {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    {K : ℕ} (u : Fin K → V) (x : V) :
    auxWord G M₁ M₂ r u x = fun i => pairSymbol G M₁ M₂ r (u i) x := rfl

public theorem trace30_prefixCount_ctx {n : ℕ} (ctx : Section74Context n) (M₁ M₂ : Set (Fin n))
    {K k m : ℕ} (u : Fin K → Fin n) (hk : k ≤ K) (D : ℕ) :
    (D + 1) * ∑ j : Fin m,
        prefixCount (fun s x => sym4 (pairSymbol ctx.graph M₁ M₂ (ctx.radius j) s x)) u k ≤
      8 * 6 ^ 7 * (m * (D + 1)) * (k + 1) ^ 7 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * n := by
  have e : ∀ j : Fin m,
      prefixCount (fun s x => sym4 (pairSymbol ctx.graph M₁ M₂ (ctx.radius j) s x)) u k =
        (univ.image (auxWord ctx.graph M₁ M₂ (ctx.radius j) (Fin.take k hk u))).card := by
    intro j
    rw [prefixCount_encode _ sym4 sym4_injective u hk]
    rfl
  rw [sum_congr rfl fun j _ => e j]
  exact trace30_ctx ctx M₁ M₂ u hk D

end BeyondImp033Order

#print axioms BeyondImp033Order.sum_prefix_words_le
#print axioms BeyondImp033Order.trace30_of_rounds_le
#print axioms BeyondImp033Order.trace30_ctx
#print axioms BeyondImp033Order.trace30_prefixCount_ctx
#print axioms BeyondImp033Order.prefixCount_encode
#print axioms BeyondImp033Order.adjSum_changes_le
#print axioms BeyondImp033Order.adjSum_le_sum_pairs
#print axioms BeyondImp033Order.take_le_take_of_le
#print axioms BeyondImp033Order.level_bound
#print axioms BeyondImp033Order.colDist_le_levels
#print axioms BeyondImp033Order.variation_eq_sum_rowChanges
#print axioms BeyondImp033Order.lexPrefixVariation_le
#print axioms BeyondImp033Order.lexPrefixVariation_le_of_tiebreak
#print axioms BeyondImp033Order.exists_sorted_order
