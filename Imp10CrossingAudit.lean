module

public import SampleHittingAudit
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ImproveAudit

open Finset BaselineAudit

@[expose] public def pairSum {α : Type*} (f : α → α → ℕ) : List α → ℕ
  | a :: b :: l => f a b + pairSum f (b :: l)
  | _ => 0

@[simp] public theorem pairSum_nil {α : Type*} (f : α → α → ℕ) : pairSum f [] = 0 := rfl

@[simp] public theorem pairSum_singleton {α : Type*} (f : α → α → ℕ) (a : α) :
    pairSum f [a] = 0 := rfl

@[simp] public theorem pairSum_cons_cons {α : Type*} (f : α → α → ℕ) (a b : α) (l : List α) :
    pairSum f (a :: b :: l) = f a b + pairSum f (b :: l) := rfl

public theorem pairSum_finset_sum {α ι : Type*} (s : Finset ι) (g : ι → α → α → ℕ) :
    ∀ l : List α, pairSum (fun a b => ∑ i ∈ s, g i a b) l = ∑ i ∈ s, pairSum (g i) l
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [pairSum_cons_cons, pairSum_finset_sum s g (b :: l), ← Finset.sum_add_distrib]
    rfl

public theorem pairSum_append {α : Type*} (f : α → α → ℕ) :
    ∀ (l₁ l₂ : List α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      pairSum f (l₁ ++ l₂) = pairSum f l₁ + f (l₁.getLast h₁) (l₂.head h₂) + pairSum f l₂
  | [], _, h, _ => absurd rfl h
  | [a], b :: l₂, _, _ => by simp
  | a :: a' :: l₁, l₂, _, h₂ => by
    have := pairSum_append f (a' :: l₁) l₂ (List.cons_ne_nil _ _) h₂
    simp only [List.cons_append, pairSum_cons_cons] at this ⊢
    rw [this, List.getLast_cons (List.cons_ne_nil _ _)]
    omega

public theorem pairSum_add_le {α : Type*} (D : α → α → ℕ) (W : ℕ) :
    ∀ (l : List α), l ≠ [] → (∀ x ∈ l, ∀ y ∈ l, D x y ≤ W) → pairSum D l + W ≤ l.length * W
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp
  | a :: b :: l, _, hW => by
    have ih := pairSum_add_le D W (b :: l) (List.cons_ne_nil _ _)
      (fun x hx y hy => hW x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hab := hW a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [pairSum_cons_cons, List.length_cons] at ih ⊢
    nlinarith

public theorem pairSum_le_mul {α : Type*} (D : α → α → ℕ) (W : ℕ) (hD : ∀ x y, D x y ≤ W) :
    ∀ l : List α, pairSum D l ≤ (l.length - 1) * W
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    have ih := pairSum_le_mul D W hD (b :: l)
    simp only [pairSum_cons_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have := hD a b
    rw [add_mul, one_mul]
    omega

@[expose] public def crossDist {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (x y : X) : ℕ :=
  (separatingRows rows membership x y).card

public theorem crossDist_eq_sum {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (x y : X) :
    crossDist rows membership x y =
      ∑ i ∈ rows, if membership i x ≠ membership i y then 1 else 0 := by
  unfold crossDist separatingRows
  rw [Finset.card_filter]

@[simp] public theorem crossDist_self {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (x : X) : crossDist rows membership x x = 0 := by
  simp [crossDist, separatingRows]

public theorem crossDist_comm {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (x y : X) : crossDist rows membership x y = crossDist rows membership y x := by
  unfold crossDist separatingRows
  congr 1
  ext i
  simp [ne_comm]

public theorem crossDist_triangle {I X : Type*} [DecidableEq I] (rows : Finset I)
    (membership : I → X → Bool) (x y z : X) :
    crossDist rows membership x z ≤ crossDist rows membership x y + crossDist rows membership y z := by
  unfold crossDist
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simp only [separatingRows, mem_filter, mem_union] at hi ⊢
  by_cases h : membership i x = membership i y
  · exact Or.inr ⟨hi.1, h ▸ hi.2⟩
  · exact Or.inl ⟨hi.1, h⟩

public theorem crossDist_le_card {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (x y : X) : crossDist rows membership x y ≤ rows.card :=
  card_le_card (filter_subset _ _)

@[expose] public def orderCost {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (l : List X) : ℕ :=
  pairSum (crossDist rows membership) l

public theorem orderCost_le {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (l : List X) : orderCost rows membership l ≤ (l.length - 1) * rows.card :=
  pairSum_le_mul _ _ (crossDist_le_card rows membership) l

@[expose] public def runsFrom {X : Type*} (p : X → Bool) : Bool → List X → ℕ
  | _, [] => 0
  | prev, a :: l => (if p a = true ∧ prev = false then 1 else 0) + runsFrom p (p a) l

@[expose] public def changesFrom {X : Type*} (p : X → Bool) : Bool → List X → ℕ
  | _, [] => 0
  | prev, a :: l => (if p a ≠ prev then 1 else 0) + changesFrom p (p a) l

@[expose] public def lastFrom {X : Type*} (p : X → Bool) : Bool → List X → Bool
  | prev, [] => prev
  | _, a :: l => lastFrom p (p a) l

@[expose] public def rowRuns {X : Type*} (p : X → Bool) (l : List X) : ℕ :=
  runsFrom p false l

@[expose] public def totalRuns {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (l : List X) : ℕ :=
  ∑ i ∈ rows, rowRuns (membership i) l

public theorem two_mul_runsFrom {X : Type*} (p : X → Bool) :
    ∀ (prev : Bool) (l : List X),
      2 * runsFrom p prev l + (if prev then 1 else 0) =
        changesFrom p prev l + (if lastFrom p prev l then 1 else 0)
  | prev, [] => by cases prev <;> simp [runsFrom, changesFrom, lastFrom]
  | prev, a :: l => by
    have ih := two_mul_runsFrom p (p a) l
    simp only [runsFrom, changesFrom, lastFrom]
    rcases Bool.eq_false_or_eq_true (p a) with hpa | hpa <;> cases prev <;>
      simp only [hpa] at ih ⊢ <;> simp at ih ⊢ <;> omega

public theorem changesFrom_eq_pairSum {X : Type*} (p : X → Bool) :
    ∀ (a : X) (l : List X),
      changesFrom p (p a) l = pairSum (fun x y => if p x ≠ p y then 1 else 0) (a :: l)
  | a, [] => by simp [changesFrom]
  | a, b :: l => by
    rw [pairSum_cons_cons, ← changesFrom_eq_pairSum p b l]
    simp only [changesFrom, ne_comm]

public theorem two_mul_rowRuns_le {X : Type*} (p : X → Bool) (l : List X) :
    2 * rowRuns p l ≤ pairSum (fun x y => if p x ≠ p y then 1 else 0) l + 2 := by
  cases l with
  | nil => simp [rowRuns, runsFrom]
  | cons a l =>
    have h := two_mul_runsFrom p false (a :: l)
    have hc : changesFrom p false (a :: l) =
        (if p a ≠ false then 1 else 0) + changesFrom p (p a) l := rfl
    rw [hc, changesFrom_eq_pairSum] at h
    unfold rowRuns
    split_ifs at h <;> omega

@[simp] public theorem totalRuns_nil {I X : Type*} (rows : Finset I) (membership : I → X → Bool) :
    totalRuns rows membership [] = 0 := by
  simp [totalRuns, rowRuns, runsFrom]

public theorem two_mul_totalRuns_le {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (l : List X) :
    2 * totalRuns rows membership l ≤ 2 * rows.card + orderCost rows membership l := by
  have hsum : orderCost rows membership l =
      ∑ i ∈ rows, pairSum (fun x y => if membership i x ≠ membership i y then 1 else 0) l := by
    unfold orderCost
    rw [← pairSum_finset_sum]
    congr 1
    funext x y
    exact crossDist_eq_sum rows membership x y
  rw [hsum, totalRuns, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := two_mul_rowRuns_le (membership i) l
  omega

@[expose] public def BlocksWithin {α : Type*} (D : α → α → ℕ) (W : ℕ)
    (bs : List (α × List α)) : Prop :=
  ∀ rb ∈ bs, rb.1 ∈ rb.2 ∧ ∀ x ∈ rb.2, ∀ y ∈ rb.2, D x y ≤ W

@[expose] public def blocksSize {α : Type*} (bs : List (α × List α)) : ℕ :=
  (bs.map fun rb => rb.2.length).sum

private theorem flatMap_ne_nil {α : Type*} (rb : α × List α) (bs : List (α × List α))
    (h : rb.1 ∈ rb.2) : (rb :: bs).flatMap Prod.snd ≠ [] := by
  intro e
  have : rb.1 ∈ (rb :: bs).flatMap Prod.snd :=
    List.mem_flatMap.mpr ⟨rb, List.mem_cons_self, h⟩
  rw [e] at this
  simp at this

private theorem flatMap_head_mem {α : Type*} (rb : α × List α) (bs : List (α × List α))
    (h : rb.1 ∈ rb.2) (hne : (rb :: bs).flatMap Prod.snd ≠ []) :
    ((rb :: bs).flatMap Prod.snd).head hne ∈ rb.2 := by
  have hb : rb.2 ≠ [] := List.ne_nil_of_mem h
  simp only [List.flatMap_cons]
  rw [List.head_append_of_ne_nil hb]
  exact List.head_mem hb

public theorem pairSum_flatMap_add_le {α : Type*} (D : α → α → ℕ)
    (tri : ∀ a b c, D a c ≤ D a b + D b c) (W : ℕ) :
    ∀ bs : List (α × List α), bs ≠ [] → BlocksWithin D W bs →
      pairSum D (bs.flatMap Prod.snd) + 2 * W ≤
        pairSum D (bs.map Prod.fst) + (blocksSize bs + bs.length) * W
  | [], h, _ => absurd rfl h
  | [rb], _, hB => by
    obtain ⟨hr, hW⟩ := hB rb List.mem_cons_self
    have := pairSum_add_le D W rb.2 (List.ne_nil_of_mem hr) hW
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, pairSum_singleton, blocksSize, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    nlinarith
  | rb :: rb' :: rest, _, hB => by
    obtain ⟨hr, hW⟩ := hB rb List.mem_cons_self
    obtain ⟨hr', hW'⟩ := hB rb' (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := pairSum_flatMap_add_le D tri W (rb' :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have hb : rb.2 ≠ [] := List.ne_nil_of_mem hr
    have hne := flatMap_ne_nil rb' rest hr'
    have hsplit : (rb :: rb' :: rest).flatMap Prod.snd = rb.2 ++ (rb' :: rest).flatMap Prod.snd :=
      List.flatMap_cons
    have happ := pairSum_append D rb.2 _ hb hne
    have hblock := pairSum_add_le D W rb.2 hb hW

    have hjoin : D (rb.2.getLast hb) (((rb' :: rest).flatMap Prod.snd).head hne) ≤
        W + D rb.1 rb'.1 + W := by
      have h1 := tri (rb.2.getLast hb) rb.1 (((rb' :: rest).flatMap Prod.snd).head hne)
      have h2 := tri rb.1 rb'.1 (((rb' :: rest).flatMap Prod.snd).head hne)
      have h3 := hW _ (List.getLast_mem hb) _ hr
      have h4 := hW' _ hr' _ (flatMap_head_mem rb' rest hr' hne)
      omega
    have hreps : pairSum D ((rb :: rb' :: rest).map Prod.fst) =
        D rb.1 rb'.1 + pairSum D ((rb' :: rest).map Prod.fst) := by
      simp only [List.map_cons, pairSum_cons_cons]
    have hsize : blocksSize (rb :: rb' :: rest) = rb.2.length + blocksSize (rb' :: rest) := by
      simp [blocksSize]
    rw [hsplit, happ, hreps, hsize, List.length_cons]
    nlinarith

public theorem length_le_blocksSize {α : Type*} {D : α → α → ℕ} {W : ℕ} :
    ∀ bs : List (α × List α), BlocksWithin D W bs → bs.length ≤ blocksSize bs
  | [], _ => by simp [blocksSize]
  | rb :: rest, hB => by
    have h := length_le_blocksSize rest (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have hpos : 0 < rb.2.length := List.length_pos_of_mem (hB rb List.mem_cons_self).1
    simp only [blocksSize, List.map_cons, List.sum_cons, List.length_cons] at h ⊢
    omega

public theorem pairSum_flatMap_le {α : Type*} (D : α → α → ℕ)
    (tri : ∀ a b c, D a c ≤ D a b + D b c) (W : ℕ) (bs : List (α × List α))
    (hB : BlocksWithin D W bs) :
    pairSum D (bs.flatMap Prod.snd) ≤ pairSum D (bs.map Prod.fst) + 2 * blocksSize bs * W := by
  by_cases hne : bs = []
  · subst hne; simp
  have h := pairSum_flatMap_add_le D tri W bs hne hB
  have hq := length_le_blocksSize bs hB
  have : (blocksSize bs + bs.length) * W ≤ 2 * blocksSize bs * W :=
    Nat.mul_le_mul_right _ (by omega)
  omega

public theorem flatMap_contiguous {α : Type*} (bs : List (α × List α)) (j : ℕ)
    (hj : j < bs.length) :
    bs.flatMap Prod.snd =
      (bs.take j).flatMap Prod.snd ++ bs[j].2 ++ (bs.drop (j + 1)).flatMap Prod.snd := by
  have e : bs = bs.take j ++ bs[j] :: bs.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => rw [e]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

public theorem nodup_flatMap_block_disjoint {α : Type*} (bs : List (α × List α)) (j : ℕ)
    (hj : j < bs.length) (hnd : (bs.flatMap Prod.snd).Nodup) (x : α) (hx : x ∈ bs[j].2) :
    x ∉ (bs.take j).flatMap Prod.snd ∧ x ∉ (bs.drop (j + 1)).flatMap Prod.snd := by
  rw [flatMap_contiguous bs j hj] at hnd
  rw [List.nodup_append, List.nodup_append] at hnd
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hnd.1.2.2 x h x hx rfl
  · exact hnd.2.2 x (List.mem_append_right _ hx) x h rfl

#print axioms two_mul_totalRuns_le
#print axioms pairSum_flatMap_add_le
#print axioms pairSum_flatMap_le
#print axioms flatMap_contiguous
#print axioms nodup_flatMap_block_disjoint
#print axioms crossDist_triangle

end ImproveAudit
