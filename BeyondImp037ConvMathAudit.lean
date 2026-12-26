module

public import BeyondImp035ConvAudit
public import Imp12ConvMathAudit
public import Imp12BridgeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037ConvMath

open BaselineAudit ImproveAudit Finset BeyondImp033Conv

section Streams

variable {α β γ : Type*}

@[expose] public def look (d : α) : List (ℕ × α) → ℕ → α
  | [], _ => d
  | e :: s, x => if e.1 ≤ x then look e.2 s x else d

@[expose] public def StrictPos (s : List (ℕ × α)) : Prop :=
  s.Pairwise (fun a b ↦ a.1 < b.1)

@[simp] public theorem look_nil (d : α) (x : ℕ) : look d [] x = d := rfl

public theorem look_cons (d : α) (e : ℕ × α) (s : List (ℕ × α)) (x : ℕ) :
    look d (e :: s) x = if e.1 ≤ x then look e.2 s x else d := rfl

public theorem look_eq_lastLe (d : α) :
    ∀ (s : List (ℕ × α)), StrictPos s → ∀ x,
      look d s x = (((s.filter fun e ↦ decide (e.1 ≤ x)).getLast?).map Prod.snd).getD d
  | [], _, x => by simp
  | e :: s, hs, x => by
    obtain ⟨he, hs'⟩ := List.pairwise_cons.mp hs
    have ih := look_eq_lastLe e.2 s hs' x
    by_cases hx : e.1 ≤ x
    · rw [look_cons, ite_eq_left hx, ih, List.filter_cons_of_pos (by simpa using hx),
        List.getLast?_cons]
      cases (s.filter fun e ↦ decide (e.1 ≤ x)).getLast? <;> simp
    · have hnil : (s.filter fun e ↦ decide (e.1 ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        have := he a ha
        simp only [decide_eq_true_eq]
        omega
      rw [look_cons, ite_eq_right hx, List.filter_cons_of_neg (by simpa using hx), hnil]
      simp

public theorem look_map (f : α → β) (d : α) :
    ∀ (s : List (ℕ × α)) (x : ℕ),
      look (f d) (s.map fun e ↦ (e.1, f e.2)) x = f (look d s x)
  | [], x => rfl
  | e :: s, x => by
    simp only [List.map_cons, look_cons]
    split_ifs
    · exact look_map f e.2 s x
    · rfl

public theorem look_mem (d : α) :
    ∀ (s : List (ℕ × α)) (x : ℕ), look d s x = d ∨ look d s x ∈ s.map Prod.snd
  | [], x => Or.inl rfl
  | e :: s, x => by
    rw [look_cons]
    split_ifs
    · rcases look_mem e.2 s x with h | h
      · exact Or.inr (by simp [h])
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact Or.inl rfl

public theorem strictPos_map (f : α → β) {s : List (ℕ × α)} (hs : StrictPos s) :
    StrictPos (s.map fun e ↦ (e.1, f e.2)) := by
  unfold StrictPos at *
  rw [List.pairwise_map]
  exact hs

public theorem length_le_of_strictPos {s : List (ℕ × α)} (hs : StrictPos s) {N : ℕ}
    (hN : ∀ e ∈ s, e.1 ≤ N) : s.length ≤ N + 1 := by
  have hnd : (s.map Prod.fst).Nodup := by
    unfold StrictPos at hs
    exact (List.pairwise_map.mpr hs).imp (fun h ↦ ne_of_lt h)
  have hsub : (s.map Prod.fst).toFinset ⊆ range (N + 1) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact mem_range.mpr (Nat.lt_succ_of_le (hN e he))
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, card_range, List.length_map] at this
  exact this

@[expose] public def inRuns (runs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  runs.any fun r ↦ decide (r.1 ≤ x ∧ x < r.2)

public theorem inRuns_iff (runs : List (ℕ × ℕ)) (x : ℕ) : inRuns runs x = true ↔ x ∈ runSet runs := by
  unfold inRuns runSet
  simp

@[expose] public def leafEv : List (ℕ × ℕ) → List (ℕ × Bool)
  | [] => []
  | r :: rs => (r.1, true) :: (r.2, false) :: leafEv rs

public theorem leafEv_length : ∀ runs : List (ℕ × ℕ), (leafEv runs).length = 2 * runs.length
  | [] => rfl
  | r :: rs => by
    simp only [leafEv, List.length_cons, leafEv_length rs]
    ring

public theorem mem_leafEv_pos {runs : List (ℕ × ℕ)} {e : ℕ × Bool} (he : e ∈ leafEv runs) :
    ∃ r ∈ runs, e.1 = r.1 ∨ e.1 = r.2 := by
  induction runs with
  | nil => simp [leafEv] at he
  | cons r rs ih =>
    simp only [leafEv, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨r, by simp, Or.inl rfl⟩
    · exact ⟨r, by simp, Or.inr rfl⟩
    · obtain ⟨r', hr', h⟩ := ih he
      exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

public theorem leafEv_strictPos {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) :
    StrictPos (leafEv runs) := by
  induction runs with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    obtain ⟨hpos, hsep⟩ := hc
    obtain ⟨hr, hrs⟩ := List.pairwise_cons.mp hsep
    have hc' : CanonicalRuns rs := ⟨fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx), hrs⟩
    have later : ∀ e ∈ leafEv rs, r.2 < e.1 := by
      intro e he
      obtain ⟨r', hr', h⟩ := mem_leafEv_pos he
      have h1 := hr r' hr'
      have h2 := hpos r' (List.mem_cons_of_mem _ hr')
      rcases h with h | h <;> omega
    have h0 := hpos r (by simp)
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (ih hc'))
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact h0
      · have := later e he; simp only; omega
    · intro e he; exact later e he

public theorem leafEv_pos_le {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) {N : ℕ}
    (hN : ∀ r ∈ runs, r.2 ≤ N) : ∀ e ∈ leafEv runs, e.1 ≤ N := by
  intro e he
  obtain ⟨r, hr, h⟩ := mem_leafEv_pos he
  have := hc.1 r hr
  have := hN r hr
  rcases h with h | h <;> omega

private theorem inRuns_false_of_lt {rs : List (ℕ × ℕ)} {x : ℕ} (h : ∀ r ∈ rs, x < r.1) :
    inRuns rs x = false := by
  unfold inRuns
  rw [List.any_eq_false]
  intro r hr
  have := h r hr
  simp only [decide_eq_true_eq, not_and, not_lt]
  omega

public theorem look_leafEv {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) (x : ℕ) :
    look false (leafEv runs) x = inRuns runs x := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hpos, hsep⟩ := hc
    obtain ⟨hr, hrs⟩ := List.pairwise_cons.mp hsep
    have hc' : CanonicalRuns rs := ⟨fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx), hrs⟩
    have h0 := hpos r (by simp)
    have hcons : inRuns (r :: rs) x = (decide (r.1 ≤ x ∧ x < r.2) || inRuns rs x) := by
      simp [inRuns]
    simp only [leafEv, look_cons]
    rw [hcons]
    by_cases h1 : r.1 ≤ x
    · by_cases h2 : r.2 ≤ x
      · rw [ite_eq_left h1, ite_eq_left h2, ih hc']
        simp [show ¬ x < r.2 by omega]
      · rw [ite_eq_left h1, ite_eq_right h2]
        simp [h1, show x < r.2 by omega]
    · rw [ite_eq_right h1, inRuns_false_of_lt (fun r' hr' ↦ by have := hr r' hr'; omega)]
      simp [h1]

end Streams

section Merge

variable {α β : Type*}

@[expose] public def mergeEv : α → β → List (ℕ × α) → List (ℕ × β) → List (ℕ × (α × β))
  | _, _, [], [] => []
  | _, b, e :: s, [] => (e.1, (e.2, b)) :: mergeEv e.2 b s []
  | a, _, [], f :: t => (f.1, (a, f.2)) :: mergeEv a f.2 [] t
  | a, b, e :: s, f :: t =>
    if e.1 < f.1 then (e.1, (e.2, b)) :: mergeEv e.2 b s (f :: t)
    else if f.1 < e.1 then (f.1, (a, f.2)) :: mergeEv a f.2 (e :: s) t
    else (e.1, (e.2, f.2)) :: mergeEv e.2 f.2 s t
termination_by _ _ s t => s.length + t.length

public theorem look_mergeEv (a : α) (b : β) (A : List (ℕ × α)) (B : List (ℕ × β)) (x : ℕ) :
    look (a, b) (mergeEv a b A B) x = (look a A x, look b B x) := by
  fun_induction mergeEv a b A B with
  | case1 a b => rfl
  | case2 a b e s ih =>
    rw [look_cons, look_cons]
    split_ifs
    · rw [ih]
    · rfl
  | case3 a b f t ih =>
    rw [look_cons, look_cons]
    split_ifs
    · rw [ih]
    · rfl
  | case4 a b e s f t h ih =>
    rw [look_cons, look_cons, look_cons]
    by_cases hx : e.1 ≤ x
    · rw [ite_eq_left hx, ite_eq_left hx, ih, look_cons]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (by omega)]
  | case5 a b e s f t h h' ih =>
    rw [look_cons, look_cons, look_cons]
    by_cases hx : f.1 ≤ x
    · rw [ite_eq_left hx, ite_eq_left hx, ih, look_cons]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (by omega)]
  | case6 a b e s f t h h' ih =>
    have he : e.1 = f.1 := by omega
    rw [look_cons, look_cons, look_cons]
    by_cases hx : e.1 ≤ x
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left (by omega), ih]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (by omega)]

public theorem mergeEv_length_le (a : α) (b : β) (A : List (ℕ × α)) (B : List (ℕ × β)) :
    (mergeEv a b A B).length ≤ A.length + B.length := by
  fun_induction mergeEv a b A B with
  | case1 => simp
  | case2 a b e s ih => simp only [List.length_cons]; omega
  | case3 a b f t ih => simp only [List.length_cons]; omega
  | case4 a b e s f t h ih => simp only [List.length_cons] at ih ⊢; omega
  | case5 a b e s f t h h' ih => simp only [List.length_cons] at ih ⊢; omega
  | case6 a b e s f t h h' ih => simp only [List.length_cons] at ih ⊢; omega

public theorem mergeEv_pos (a : α) (b : β) (A : List (ℕ × α)) (B : List (ℕ × β)) :
    ∀ e ∈ mergeEv a b A B, (∃ e' ∈ A, e'.1 = e.1) ∨ ∃ f' ∈ B, f'.1 = e.1 := by
  fun_induction mergeEv a b A B with
  | case1 => simp
  | case2 a b e s ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl ⟨e, by simp, rfl⟩
    · rcases ih g hg with ⟨e', he', h⟩ | ⟨f', hf', _⟩
      · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h⟩
      · simp at hf'
  | case3 a b f t ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr ⟨f, by simp, rfl⟩
    · rcases ih g hg with ⟨e', he', _⟩ | ⟨f', hf', h⟩
      · simp at he'
      · exact Or.inr ⟨f', List.mem_cons_of_mem _ hf', h⟩
  | case4 a b e s f t h ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl ⟨e, by simp, rfl⟩
    · rcases ih g hg with ⟨e', he', h⟩ | ⟨f', hf', h⟩
      · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h⟩
      · exact Or.inr ⟨f', hf', h⟩
  | case5 a b e s f t h h' ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inr ⟨f, by simp, rfl⟩
    · rcases ih g hg with ⟨e', he', h⟩ | ⟨f', hf', h⟩
      · exact Or.inl ⟨e', he', h⟩
      · exact Or.inr ⟨f', List.mem_cons_of_mem _ hf', h⟩
  | case6 a b e s f t h h' ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl ⟨e, by simp, rfl⟩
    · rcases ih g hg with ⟨e', he', h⟩ | ⟨f', hf', h⟩
      · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h⟩
      · exact Or.inr ⟨f', List.mem_cons_of_mem _ hf', h⟩

public theorem mergeEv_strictPos (a : α) (b : β) (A : List (ℕ × α)) (B : List (ℕ × β))
    (hA : StrictPos A) (hB : StrictPos B) : StrictPos (mergeEv a b A B) := by
  fun_induction mergeEv a b A B with
  | case1 => exact List.Pairwise.nil
  | case2 a b e s ih =>
    obtain ⟨he, hs⟩ := List.pairwise_cons.mp hA
    refine List.Pairwise.cons (fun g hg ↦ ?_) (ih hs hB)
    rcases mergeEv_pos _ _ _ _ g hg with ⟨e', he', h⟩ | ⟨f', hf', _⟩
    · rw [← h]; exact he e' he'
    · simp at hf'
  | case3 a b f t ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hB
    refine List.Pairwise.cons (fun g hg ↦ ?_) (ih hA ht)
    rcases mergeEv_pos _ _ _ _ g hg with ⟨e', he', _⟩ | ⟨f', hf', h⟩
    · simp at he'
    · rw [← h]; exact hf f' hf'
  | case4 a b e s f t h ih =>
    obtain ⟨he, hs⟩ := List.pairwise_cons.mp hA
    have hf := (List.pairwise_cons.mp hB).1
    refine List.Pairwise.cons (fun g hg ↦ ?_) (ih hs hB)
    rcases mergeEv_pos _ _ _ _ g hg with ⟨e', he', h2⟩ | ⟨f', hf', h2⟩
    · rw [← h2]; exact he e' he'
    · rw [← h2]
      rcases List.mem_cons.mp hf' with rfl | hf'
      · exact h
      · exact lt_trans h (hf f' hf')
  | case5 a b e s f t h h' ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hB
    have he := (List.pairwise_cons.mp hA).1
    refine List.Pairwise.cons (fun g hg ↦ ?_) (ih hA ht)
    rcases mergeEv_pos _ _ _ _ g hg with ⟨e', he', h2⟩ | ⟨f', hf', h2⟩
    · rw [← h2]
      rcases List.mem_cons.mp he' with rfl | he'
      · exact h'
      · exact lt_trans h' (he e' he')
    · rw [← h2]; exact hf f' hf'
  | case6 a b e s f t h h' ih =>
    obtain ⟨he, hs⟩ := List.pairwise_cons.mp hA
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp hB
    refine List.Pairwise.cons (fun g hg ↦ ?_) (ih hs ht)
    rcases mergeEv_pos _ _ _ _ g hg with ⟨e', he', h2⟩ | ⟨f', hf', h2⟩
    · rw [← h2]; exact he e' he'
    · rw [← h2]; have := hf f' hf'; simp only; omega

@[expose] public def naiveMergeEv : α → β → List (ℕ × α) → List (ℕ × β) → List (ℕ × (α × β))
  | _, _, [], [] => []
  | _, b, e :: s, [] => (e.1, (e.2, b)) :: naiveMergeEv e.2 b s []
  | a, _, [], f :: t => (f.1, (a, f.2)) :: naiveMergeEv a f.2 [] t
  | a, b, e :: s, f :: t =>
    if f.1 < e.1 then (f.1, (a, f.2)) :: naiveMergeEv a f.2 (e :: s) t
    else (e.1, (e.2, b)) :: naiveMergeEv e.2 b s (f :: t)
termination_by _ _ s t => s.length + t.length

public theorem naive_merge_phantom :
    naiveMergeEv false false (leafEv [(1, 2)]) (leafEv [(0, 1)]) =
      [(0, (false, true)), (1, (true, true)), (1, (true, false)), (2, (false, false))] ∧
    (∀ x, (look false (leafEv [(1, 2)]) x, look false (leafEv [(0, 1)]) x) ≠ (true, true)) ∧
    ¬ StrictPos (naiveMergeEv false false (leafEv [(1, 2)]) (leafEv [(0, 1)])) ∧
    mergeEv false false (leafEv [(1, 2)]) (leafEv [(0, 1)]) =
      [(0, (false, true)), (1, (true, false)), (2, (false, false))] := by
  have hn : naiveMergeEv false false (leafEv [(1, 2)]) (leafEv [(0, 1)]) =
      [(0, (false, true)), (1, (true, true)), (1, (true, false)), (2, (false, false))] := by
    simp [naiveMergeEv, leafEv]
  refine ⟨hn, fun x ↦ ?_, ?_, by simp [mergeEv, leafEv]⟩
  · simp only [leafEv, look_cons, look_nil]
    split_ifs <;> simp_all
  · rw [hn]
    unfold StrictPos
    simp

end Merge

section Rank

@[expose] public def lexLt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

public instance (p q : ℕ × ℕ) : Decidable (lexLt p q) := by unfold lexLt; infer_instance

@[expose] public def rnk (P : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ := (P.filter fun q ↦ lexLt q p).card

private theorem lexLt_trans {p q r : ℕ × ℕ} (h1 : lexLt p q) (h2 : lexLt q r) : lexLt p r := by
  unfold lexLt at *; omega

private theorem lexLt_irrefl (p : ℕ × ℕ) : ¬ lexLt p p := by unfold lexLt; omega

private theorem lexLt_trichotomy (p q : ℕ × ℕ) : lexLt p q ∨ p = q ∨ lexLt q p := by
  unfold lexLt
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp only [Prod.mk.injEq]
  omega

public theorem rnk_lt_rnk {P : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} (hp : p ∈ P) (h : lexLt p q) :
    rnk P p < rnk P q := by
  unfold rnk
  refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lexLt_trans hx.2 h⟩
  · have := hsub (mem_filter.mpr ⟨hp, h⟩)
    exact lexLt_irrefl p (mem_filter.mp this).2

public theorem rnk_inj {P : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} (hp : p ∈ P) (hq : q ∈ P) :
    rnk P p = rnk P q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lexLt_trichotomy p q with hl | he | hl
  · exact absurd h (ne_of_lt (rnk_lt_rnk hp hl))
  · exact he
  · exact absurd h (ne_of_gt (rnk_lt_rnk hq hl))

public theorem rnk_zero (P : Finset (ℕ × ℕ)) : rnk P (0, 0) = 0 := by
  unfold rnk
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q _
  unfold lexLt
  omega

public theorem rnk_lt_card {P : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) : rnk P p < P.card := by
  unfold rnk
  refine card_lt_card ⟨filter_subset _ _, fun hsub ↦ ?_⟩
  exact lexLt_irrefl p (mem_filter.mp (hsub hp)).2

public theorem rnk_surj {P : Finset (ℕ × ℕ)} {c : ℕ} (hc : c < P.card) : ∃ p ∈ P, rnk P p = c := by
  have himg : P.image (rnk P) = range P.card := by
    refine eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (rnk_lt_card hp)
    · rw [card_range, card_image_of_injOn (fun p hp q hq h ↦ (rnk_inj hp hq).mp h)]
  have : c ∈ P.image (rnk P) := by rw [himg]; exact mem_range.mpr hc
  obtain ⟨p, hp, h⟩ := mem_image.mp this
  exact ⟨p, hp, h⟩

@[expose] public noncomputable def unrk (P : Finset (ℕ × ℕ)) (c : ℕ) : ℕ × ℕ :=
  by classical exact if h : ∃ p ∈ P, rnk P p = c then h.choose else (0, 0)

public theorem unrk_rnk {P : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ P) : unrk P (rnk P p) = p := by
  classical
  have h : ∃ q ∈ P, rnk P q = rnk P p := ⟨p, hp, rfl⟩
  unfold unrk
  rw [dite_eq_left h]
  exact (rnk_inj h.choose_spec.1 hp).mp h.choose_spec.2

public theorem canonical_ranking (P : Finset (ℕ × ℕ)) (h0 : (0, 0) ∈ P) :
    (∀ p ∈ P, ∀ q ∈ P, rnk P p = rnk P q ↔ p = q) ∧ rnk P (0, 0) = 0 ∧
      (∀ p ∈ P, unrk P (rnk P p) = p) ∧ (∀ p ∈ P, rnk P p < P.card) ∧
      (∀ c < P.card, ∃ p ∈ P, rnk P p = c) ∧ unrk P 0 = (0, 0) :=
  ⟨fun _ hp _ hq ↦ rnk_inj hp hq, rnk_zero P, fun _ hp ↦ unrk_rnk hp, fun _ hp ↦ rnk_lt_card hp,
    fun _ hc ↦ rnk_surj hc, by have := unrk_rnk h0; rwa [rnk_zero] at this⟩

end Rank

section Tree

@[expose] public def bit (R : ℕ → List (ℕ × ℕ)) (i x : ℕ) : Bool := inRuns (R i) x

@[expose] public def cbit (R : ℕ → List (ℕ × ℕ)) (i : ℕ) (c : Option ℕ) : Bool :=
  c.elim false (bit R i)

@[expose] public def leafIds (R : ℕ → List (ℕ × ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  (leafEv (R k)).map fun e ↦ (e.1, e.2.toNat)

@[expose] public def pairEv (lv : ℕ → List (ℕ × ℕ)) (k : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  mergeEv 0 0 (lv (2 * k)) (lv (2 * k + 1))

@[expose] public def dict (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) ((range K).biUnion fun k ↦ ((pairEv lv k).map Prod.snd).toFinset)

@[expose] public def relabel (P : Finset (ℕ × ℕ)) (s : List (ℕ × (ℕ × ℕ))) : List (ℕ × ℕ) :=
  s.map fun e ↦ (e.1, rnk P e.2)

@[expose] public def lvl (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0 => leafIds R
  | h + 1 => fun k ↦ relabel (dict (lvl R H h) (2 ^ (H - (h + 1)))) (pairEv (lvl R H h) k)

@[expose] public def dictAt (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) : Finset (ℕ × ℕ) :=
  dict (lvl R H h) (2 ^ (H - (h + 1)))

@[expose] public def cid (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) (c : Option ℕ) : ℕ :=
  c.elim 0 (look 0 (lvl R H h k))

public theorem lvl_succ (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) :
    lvl R H (h + 1) k = relabel (dictAt R H h) (pairEv (lvl R H h) k) := rfl

public theorem cid_zero {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) (H k : ℕ)
    (c : Option ℕ) : cid R H 0 k c = (cbit R k c).toNat := by
  cases c with
  | none => rfl
  | some x =>
    show look (Bool.toNat false) ((leafEv (R k)).map fun e ↦ (e.1, e.2.toNat)) x = _
    rw [look_map, look_leafEv (hR k)]
    rfl

public theorem cid_succ (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) (c : Option ℕ) :
    cid R H (h + 1) k c = rnk (dictAt R H h) (cid R H h (2 * k) c, cid R H h (2 * k + 1) c) := by
  cases c with
  | none => exact (rnk_zero _).symm
  | some x =>
    show look 0 (relabel (dictAt R H h) (pairEv (lvl R H h) k)) x = _
    unfold relabel pairEv
    have hm := look_map (rnk (dictAt R H h)) ((0 : ℕ), (0 : ℕ))
      (mergeEv 0 0 (lvl R H h (2 * k)) (lvl R H h (2 * k + 1))) x
    rw [rnk_zero] at hm
    rw [hm, look_mergeEv]
    rfl

public theorem cid_pair_mem (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) {k : ℕ} (hk : k < 2 ^ (H - (h + 1)))
    (c : Option ℕ) : (cid R H h (2 * k) c, cid R H h (2 * k + 1) c) ∈ dictAt R H h := by
  cases c with
  | none => exact mem_insert_self _ _
  | some x =>
    show (look 0 (lvl R H h (2 * k)) x, look 0 (lvl R H h (2 * k + 1)) x) ∈ _
    rw [← look_mergeEv]
    rcases look_mem ((0 : ℕ), (0 : ℕ)) (pairEv (lvl R H h) k) x with h0 | h1
    · unfold pairEv at h0; rw [h0]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_range.mpr hk, ?_⟩)
      exact List.mem_toFinset.mpr h1

public theorem unrk_cid (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) {k : ℕ} (hk : k < 2 ^ (H - (h + 1)))
    (c : Option ℕ) :
    unrk (dictAt R H h) (cid R H (h + 1) k c) = (cid R H h (2 * k) c, cid R H h (2 * k + 1) c) := by
  rw [cid_succ, unrk_rnk (cid_pair_mem R H h hk c)]

private theorem div_two_pow_succ (i h : ℕ) : i / 2 ^ (h + 1) = i / 2 ^ h / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem child_lt {H h k : ℕ} (hh : h + 1 ≤ H) (hk : k < 2 ^ (H - (h + 1))) :
    2 * k + 1 < 2 ^ (H - h) := by
  have : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
    rw [← pow_succ']; congr 1; omega
  omega

public theorem cid_eq_iff {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H : ℕ} :
    ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ c c' : Option ℕ,
      cid R H h k c = cid R H h k c' ↔ ∀ i, i / 2 ^ h = k → cbit R i c = cbit R i c'
  | 0, _, k, _, c, c' => by
    rw [cid_zero hR, cid_zero hR]
    simp only [pow_zero, Nat.div_one]
    constructor
    · rintro h i rfl
      cases hb : cbit R i c <;> cases hb' : cbit R i c' <;> simp_all
    · intro h
      rw [h k rfl]
  | h + 1, hh, k, hk, c, c' => by
    have hk' : k < 2 ^ (H - (h + 1)) := hk
    have hc := child_lt hh hk'
    rw [cid_succ, cid_succ, rnk_inj (cid_pair_mem R H h hk' c) (cid_pair_mem R H h hk' c'),
      Prod.mk.injEq, cid_eq_iff hR h (by omega) (2 * k) (by omega),
      cid_eq_iff hR h (by omega) (2 * k + 1) hc]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rw [div_two_pow_succ] at hi
      rcases (by omega : i / 2 ^ h = 2 * k ∨ i / 2 ^ h = 2 * k + 1) with e | e
      · exact h1 i e
      · exact h2 i e
    · intro hall
      refine ⟨fun i e ↦ hall i ?_, fun i e ↦ hall i ?_⟩ <;> rw [div_two_pow_succ, e] <;> omega

public theorem cid_eq_zero_iff {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H h k : ℕ}
    (hh : h ≤ H) (hk : k < 2 ^ (H - h)) (c : Option ℕ) :
    cid R H h k c = 0 ↔ ∀ i, i / 2 ^ h = k → cbit R i c = false :=
  cid_eq_iff hR h hh k hk c none

public theorem lvl_length_succ_le (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) :
    (lvl R H (h + 1) k).length ≤ (lvl R H h (2 * k)).length + (lvl R H h (2 * k + 1)).length := by
  rw [lvl_succ, relabel, List.length_map]
  exact mergeEv_length_le _ _ _ _

public theorem lvl_zero_length (R : ℕ → List (ℕ × ℕ)) (H k : ℕ) :
    (lvl R H 0 k).length = 2 * (R k).length := by
  show ((leafEv (R k)).map _).length = _
  rw [List.length_map, leafEv_length]

private theorem sum_pairs (f : ℕ → ℕ) : ∀ K : ℕ,
    ∑ k ∈ range K, (f (2 * k) + f (2 * k + 1)) = ∑ k ∈ range (2 * K), f k
  | 0 => by simp
  | K + 1 => by
    rw [sum_range_succ, sum_pairs f K, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ,
      sum_range_succ]
    ring

public theorem level_sum_le (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : ∀ h K : ℕ,
    ∑ k ∈ range K, (lvl R H h k).length ≤ ∑ i ∈ range (K * 2 ^ h), 2 * (R i).length
  | 0, K => by simp [lvl_zero_length]
  | h + 1, K => by
    calc ∑ k ∈ range K, (lvl R H (h + 1) k).length
        ≤ ∑ k ∈ range K, ((lvl R H h (2 * k)).length + (lvl R H h (2 * k + 1)).length) :=
          sum_le_sum fun k _ ↦ lvl_length_succ_le R H h k
      _ = ∑ k ∈ range (2 * K), (lvl R H h k).length := sum_pairs (fun k ↦ (lvl R H h k).length) K
      _ ≤ ∑ i ∈ range (2 * K * 2 ^ h), 2 * (R i).length := level_sum_le R H h (2 * K)
      _ = ∑ i ∈ range (K * 2 ^ (h + 1)), 2 * (R i).length := by rw [pow_succ]; ring_nf

@[expose] public def Ls (R : ℕ → List (ℕ × ℕ)) (m : ℕ) : ℕ := ∑ i ∈ range m, (R i).length

private theorem sum_pad_le {R : ℕ → List (ℕ × ℕ)} {m M : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ M) : ∑ i ∈ range M, 2 * (R i).length = 2 * Ls R m := by
  rw [Ls, mul_sum]
  symm
  refine sum_subset (range_subset_range.mpr hm) fun i hi hni ↦ ?_
  rw [hpad i (by simpa using hni)]
  rfl

public theorem level_records_le {R : ℕ → List (ℕ × ℕ)} {m H : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) {h : ℕ} (hh : h ≤ H) :
    ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length ≤ 2 * Ls R m := by
  have := level_sum_le R H h (2 ^ (H - h))
  rwa [← pow_add, Nat.sub_add_cancel hh, sum_pad_le hpad hm] at this

@[expose] public def treeRecords (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : ℕ :=
  ∑ h ∈ range (H + 1), ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length

public theorem treeRecords_le {R : ℕ → List (ℕ × ℕ)} {m H : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) : treeRecords R H ≤ 2 * (H + 1) * Ls R m := by
  unfold treeRecords
  calc ∑ h ∈ range (H + 1), ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length
      ≤ ∑ h ∈ range (H + 1), 2 * Ls R m :=
        sum_le_sum fun h hh ↦ level_records_le hpad hm (by simpa [Nat.lt_succ_iff] using hh)
    _ = 2 * (H + 1) * Ls R m := by rw [sum_const, card_range, smul_eq_mul]; ring

public theorem dictAt_card_le {R : ℕ → List (ℕ × ℕ)} {m H : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) {h : ℕ} (hh : h + 1 ≤ H) : (dictAt R H h).card ≤ 1 + 2 * Ls R m := by
  unfold dictAt dict
  refine (card_insert_le _ _).trans ?_
  have hb := card_biUnion_le (s := range (2 ^ (H - (h + 1))))
    (t := fun k ↦ ((pairEv (lvl R H h) k).map Prod.snd).toFinset)
  have hl : ∀ k, ((pairEv (lvl R H h) k).map Prod.snd).toFinset.card ≤ (lvl R H (h + 1) k).length :=
    fun k ↦ by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, lvl_succ, relabel, List.length_map]
  have := (sum_le_sum fun k (_ : k ∈ range (2 ^ (H - (h + 1)))) ↦ hl k).trans
    (level_records_le hpad hm hh)
  omega

public theorem lvl_strictPos {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) (H : ℕ) :
    ∀ h k, StrictPos (lvl R H h k)
  | 0, k => strictPos_map _ (leafEv_strictPos (hR k))
  | h + 1, k => by
    rw [lvl_succ]
    exact strictPos_map _ (mergeEv_strictPos _ _ _ _ (lvl_strictPos hR H h _)
      (lvl_strictPos hR H h _))

public theorem lvl_pos_le {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {N : ℕ}
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (H : ℕ) : ∀ h k, ∀ e ∈ lvl R H h k, e.1 ≤ N
  | 0, k, e, he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact leafEv_pos_le (hR k) (hN k) e' he'
  | h + 1, k, e, he => by
    rw [lvl_succ, relabel] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rcases mergeEv_pos _ _ _ _ e' he' with ⟨g, hg, hge⟩ | ⟨g, hg, hge⟩
    · rw [← hge]; exact lvl_pos_le hR hN H h _ g hg
    · rw [← hge]; exact lvl_pos_le hR hN H h _ g hg

private theorem geom_lt : ∀ H : ℕ, ∑ h ∈ range (H + 1), 2 ^ (H - h) < 2 ^ (H + 1)
  | 0 => by simp
  | H + 1 => by
    rw [sum_range_succ']
    have := geom_lt H
    have e : ∑ h ∈ range (H + 1), 2 ^ (H + 1 - (h + 1)) = ∑ h ∈ range (H + 1), 2 ^ (H - h) :=
      sum_congr rfl fun h _ ↦ by congr 1; omega
    rw [e, pow_succ 2 (H + 1)]
    simp only [Nat.sub_zero]
    omega

public theorem treeRecords_lt {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {N : ℕ}
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (H : ℕ) : treeRecords R H < 2 ^ (H + 1) * (N + 1) := by
  unfold treeRecords
  calc ∑ h ∈ range (H + 1), ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length
      ≤ ∑ h ∈ range (H + 1), 2 ^ (H - h) * (N + 1) := by
        refine sum_le_sum fun h _ ↦ ?_
        calc ∑ k ∈ range (2 ^ (H - h)), (lvl R H h k).length
            ≤ ∑ k ∈ range (2 ^ (H - h)), (N + 1) :=
              sum_le_sum fun k _ ↦ length_le_of_strictPos (lvl_strictPos hR H h k)
                (lvl_pos_le hR hN H h k)
          _ = 2 ^ (H - h) * (N + 1) := by rw [sum_const, card_range, smul_eq_mul]
    _ = (∑ h ∈ range (H + 1), 2 ^ (H - h)) * (N + 1) := by rw [sum_mul]
    _ < 2 ^ (H + 1) * (N + 1) := Nat.mul_lt_mul_of_pos_right (geom_lt H) (Nat.succ_pos N)

end Tree

section Descent

@[expose] public def blockRows (h k : ℕ) : List ℕ := List.range' (k * 2 ^ h) (2 ^ h)

public theorem mem_blockRows {h k i : ℕ} : i ∈ blockRows h k ↔ i / 2 ^ h = k := by
  unfold blockRows
  rw [List.mem_range'_1]
  have hp : 0 < 2 ^ h := pow_pos (by norm_num) h
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hp).mpr h1)
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.succ_mul]; exact h2))
  · rintro rfl
    refine ⟨Nat.div_mul_le_self i _, ?_⟩
    have := Nat.lt_div_mul_add (a := i) hp
    linarith

public theorem blockRows_succ (h k : ℕ) :
    blockRows (h + 1) k = blockRows h (2 * k) ++ blockRows h (2 * k + 1) := by
  unfold blockRows
  rw [show (2 * k + 1) * 2 ^ h = 2 * k * 2 ^ h + 2 ^ h by ring, List.range'_append_1,
    show k * 2 ^ (h + 1) = 2 * k * 2 ^ h by ring, show 2 ^ h + 2 ^ h = 2 ^ (h + 1) by ring]

@[expose] public def diffRows (R : ℕ → List (ℕ × ℕ)) (h k : ℕ) (c c' : Option ℕ) : List ℕ :=
  (blockRows h k).filter fun i ↦ cbit R i c != cbit R i c'

@[expose] public noncomputable def descend (R : ℕ → List (ℕ × ℕ)) (H : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, k, a, b => if a = b then [] else [k]
  | h + 1, k, a, b =>
    if a = b then [] else
      descend R H h (2 * k) (unrk (dictAt R H h) a).1 (unrk (dictAt R H h) b).1 ++
        descend R H h (2 * k + 1) (unrk (dictAt R H h) a).2 (unrk (dictAt R H h) b).2

@[expose] public noncomputable def visits (R : ℕ → List (ℕ × ℕ)) (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | h + 1, k, a, b =>
    if a = b then 1 else
      1 + visits R H h (2 * k) (unrk (dictAt R H h) a).1 (unrk (dictAt R H h) b).1 +
        visits R H h (2 * k + 1) (unrk (dictAt R H h) a).2 (unrk (dictAt R H h) b).2

private theorem diffRows_nil_of_eq {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H h k : ℕ} (hh : h ≤ H) (hk : k < 2 ^ (H - h)) {c c' : Option ℕ}
    (he : cid R H h k c = cid R H h k c') : diffRows R h k c c' = [] := by
  unfold diffRows
  rw [List.filter_eq_nil_iff]
  intro i hi
  rw [(cid_eq_iff hR h hh k hk c c').mp he i (mem_blockRows.mp hi)]
  simp

private theorem diffRows_ne_nil {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H h k : ℕ} (hh : h ≤ H) (hk : k < 2 ^ (H - h)) {c c' : Option ℕ}
    (he : cid R H h k c ≠ cid R H h k c') : 0 < (diffRows R h k c c').length := by
  rw [Ne, cid_eq_iff hR h hh k hk c c'] at he
  simp only [not_forall] at he
  obtain ⟨i, hi, hne⟩ := he
  refine List.length_pos_of_mem (a := i) ?_
  unfold diffRows
  rw [List.mem_filter]
  exact ⟨mem_blockRows.mpr hi, by simpa using hne⟩

public theorem descend_eq {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H : ℕ} :
    ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ c c' : Option ℕ,
      descend R H h k (cid R H h k c) (cid R H h k c') = diffRows R h k c c'
  | 0, _, k, _, c, c' => by
    rw [descend, cid_zero hR, cid_zero hR]
    unfold diffRows blockRows
    simp only [pow_zero, mul_one]
    rw [show List.range' k 1 = [k] from rfl]
    simp only [List.filter_cons, List.filter_nil]
    cases cbit R k c <;> cases cbit R k c' <;> rfl
  | h + 1, hh, k, hk, c, c' => by
    have hk' : k < 2 ^ (H - (h + 1)) := hk
    have hc := child_lt hh hk'
    by_cases he : cid R H (h + 1) k c = cid R H (h + 1) k c'
    · rw [descend, ite_eq_left he, diffRows_nil_of_eq hR hh hk he]
    · rw [descend, ite_eq_right he, unrk_cid R H h hk', unrk_cid R H h hk',
        descend_eq hR (H := H) h (by omega) (2 * k) (by omega),
        descend_eq hR (H := H) h (by omega) (2 * k + 1) hc]
      unfold diffRows
      rw [blockRows_succ, List.filter_append]

public theorem visits_le {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H : ℕ} :
    ∀ h, h ≤ H → ∀ k, k < 2 ^ (H - h) → ∀ c c' : Option ℕ,
      visits R H h k (cid R H h k c) (cid R H h k c') ≤ 1 + 2 * h * (diffRows R h k c c').length
  | 0, _, k, _, c, c' => by simp [visits]
  | h + 1, hh, k, hk, c, c' => by
    have hk' : k < 2 ^ (H - (h + 1)) := hk
    have hc := child_lt hh hk'
    by_cases he : cid R H (h + 1) k c = cid R H (h + 1) k c'
    · rw [visits, ite_eq_left he]; omega
    · have hpos := diffRows_ne_nil hR hh hk he
      rw [visits, ite_eq_right he, unrk_cid R H h hk', unrk_cid R H h hk']
      have i1 := visits_le hR (H := H) h (by omega) (2 * k) (by omega) c c'
      have i2 := visits_le hR (H := H) h (by omega) (2 * k + 1) hc c c'
      have hd : (diffRows R (h + 1) k c c').length =
          (diffRows R h (2 * k) c c').length + (diffRows R h (2 * k + 1) c c').length := by
        unfold diffRows
        rw [blockRows_succ, List.filter_append, List.length_append]
      rw [hd] at hpos ⊢
      nlinarith

end Descent

section Target

@[expose] public def tcol (μ : List ℕ) (j : ℕ) : Option ℕ := if j = 0 then none else μ[j - 1]?

@[expose] public noncomputable def targetEvents (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) :
    List (ℕ × ℕ) :=
  (List.range (μ.length + 1)).flatMap fun j ↦
    (descend R H H 0 (cid R H H 0 (tcol μ j)) (cid R H H 0 (tcol μ (j + 1)))).map fun i ↦ (i, j)

@[expose] public noncomputable def totalVisits (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) : ℕ :=
  ∑ j ∈ range (μ.length + 1), visits R H H 0 (cid R H H 0 (tcol μ j)) (cid R H H 0 (tcol μ (j + 1)))

@[expose] public noncomputable def rowEvents (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (i : ℕ) :
    List ℕ :=
  ((targetEvents R H μ).filter fun e ↦ decide (e.1 = i)).map Prod.snd

@[expose] public noncomputable def targetRuns (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ)
    (i : ℕ) : List (ℕ × ℕ) :=
  pairUp (rowEvents R H μ i)

@[expose] public def Lt (R : ℕ → List (ℕ × ℕ)) (m : ℕ) (μ : List ℕ) : ℕ :=
  ∑ i ∈ range m, rowRuns (bit R i) μ

public theorem descend_root {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) (H : ℕ)
    (c c' : Option ℕ) :
    descend R H H 0 (cid R H H 0 c) (cid R H H 0 c') =
      (List.range (2 ^ H)).filter fun i ↦ cbit R i c != cbit R i c' := by
  rw [descend_eq hR H le_rfl 0 (by simp) c c']
  unfold diffRows blockRows
  rw [zero_mul, List.range_eq_range']

private theorem filter_map_pair {l : List ℕ} (hl : l.Nodup) (i j : ℕ) :
    ((l.map fun a ↦ (a, j)).filter fun e ↦ decide (e.1 = i)).map Prod.snd =
      if i ∈ l then [j] else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.filter_cons]
    by_cases hai : a = i
    · subst hai
      have hnil : ((l.map fun b ↦ (b, j)).filter fun e ↦ decide (e.1 = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
        simp only [decide_eq_true_eq]
        rintro rfl
        exact ha hb
      rw [hnil]
      simp
    · have h1 : decide ((a, j).1 = i) = false := decide_eq_false hai
      rw [h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih hl']
      simp [Ne.symm hai]

private theorem rowEvents_flat {L : List ℕ} {f : ℕ → List ℕ} (hf : ∀ j, (f j).Nodup) (i : ℕ) :
    (((L.flatMap fun j ↦ (f j).map fun a ↦ (a, j)).filter fun e ↦ decide (e.1 = i)).map
      Prod.snd) = L.filter fun j ↦ decide (i ∈ f j) := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, ih, filter_map_pair (hf j),
      List.filter_cons]
    by_cases h : i ∈ f j <;> simp [h]

public theorem tcol_zero (μ : List ℕ) : tcol μ 0 = none := rfl

public theorem tcol_succ (μ : List ℕ) (j : ℕ) : tcol μ (j + 1) = μ[j]? := rfl

private theorem cbit_tcol_succ (R : ℕ → List (ℕ × ℕ)) (i : ℕ) (μ : List ℕ) (j : ℕ) :
    cbit R i (tcol μ (j + 1)) = atPos (bit R i) μ j := by
  rw [tcol_succ]
  unfold cbit atPos
  cases μ[j]? <;> rfl

private theorem lt_of_differ {R : ℕ → List (ℕ × ℕ)} {i : ℕ} {μ : List ℕ} {j : ℕ}
    (h : cbit R i (tcol μ j) ≠ cbit R i (tcol μ (j + 1))) : j < μ.length + 1 := by
  by_contra hj
  apply h
  have e1 : tcol μ (j + 1) = none := by
    rw [tcol_succ]; exact List.getElem?_eq_none (by omega)
  have e0 : tcol μ j = none := by
    unfold tcol
    rw [ite_eq_right (by omega)]
    exact List.getElem?_eq_none (by omega)
  rw [e0, e1]

public theorem mem_bd_listPos_iff (R : ℕ → List (ℕ × ℕ)) (i : ℕ) (μ : List ℕ) (j : ℕ) :
    j ∈ bd (listPos (bit R i) μ) ↔ cbit R i (tcol μ j) ≠ cbit R i (tcol μ (j + 1)) := by
  rw [mem_bd, mem_listPos, ← cbit_tcol_succ]
  unfold PrevIn
  cases j with
  | zero =>
    rw [tcol_zero]
    simp [cbit]
  | succ j =>
    rw [mem_listPos, ← cbit_tcol_succ]
    simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel]
    cases cbit R i (tcol μ (j + 1)) <;> cases cbit R i (tcol μ (j + 1 + 1)) <;> simp

public theorem rowEvents_eq {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H i : ℕ}
    (hi : i < 2 ^ H) (μ : List ℕ) :
    rowEvents R H μ i = (List.range (μ.length + 1)).filter
      fun j ↦ cbit R i (tcol μ j) != cbit R i (tcol μ (j + 1)) := by
  unfold rowEvents targetEvents
  simp only [descend_root hR]
  rw [rowEvents_flat (fun j ↦ (List.nodup_range).filter _)]
  congr 1
  funext j
  cases h1 : cbit R i (tcol μ j) <;> cases h2 : cbit R i (tcol μ (j + 1)) <;>
    simp [hi, h1, h2]

public theorem targetRuns_exact {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H i : ℕ}
    (hi : i < 2 ^ H) (μ : List ℕ) :
    (rowEvents R H μ i).Pairwise (· < ·) ∧
      (∀ j, j ∈ rowEvents R H μ i ↔ j ∈ bd (listPos (bit R i) μ)) ∧
      targetRuns R H μ i = canonRunList (listPos (bit R i) μ) ∧
      CanonicalRuns (targetRuns R H μ i) ∧
      runSet (targetRuns R H μ i) = (listPos (bit R i) μ : Set ℕ) ∧
      (targetRuns R H μ i).length = rowRuns (bit R i) μ ∧
      ∀ r ∈ targetRuns R H μ i, r.2 ≤ μ.length := by
  have hs : (rowEvents R H μ i).Pairwise (· < ·) := by
    rw [rowEvents_eq hR hi]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have hm : ∀ j, j ∈ rowEvents R H μ i ↔ j ∈ bd (listPos (bit R i) μ) := by
    intro j
    rw [rowEvents_eq hR hi, List.mem_filter, List.mem_range, mem_bd_listPos_iff]
    constructor
    · rintro ⟨_, h⟩; simpa using h
    · intro h; exact ⟨lt_of_differ h, by simpa using h⟩
  obtain ⟨e1, e2, e3, e4, _⟩ := decode_bd hs hm
  refine ⟨hs, hm, e1, e2, e3, ?_, ?_⟩
  · unfold targetRuns; rw [e4, card_starts_listPos]
  · unfold targetRuns; rw [e1]
    exact sortedRuns_stop_le (listPos_subset_range _ _)

private theorem length_filter_range (p : ℕ → Bool) : ∀ M : ℕ,
    ((List.range M).filter p).length = ((range M).filter fun i ↦ p i = true).card
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range p M,
      range_add_one, filter_insert]
    by_cases hp : p M = true
    · rw [ite_eq_left hp, card_insert_of_notMem (by simp)]
      simp [hp]
    · simp [hp]

private theorem list_sum_range (g : ℕ → ℕ) : ∀ M : ℕ,
    ((List.range M).map g).sum = ∑ j ∈ range M, g j
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g M, sum_range_succ]
    simp

@[expose] public def hamming (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (j : ℕ) : ℕ :=
  ((List.range (2 ^ H)).filter fun i ↦ cbit R i (tcol μ j) != cbit R i (tcol μ (j + 1))).length

private theorem rowRuns_pad {R : ℕ → List (ℕ × ℕ)} {i : ℕ} (h : R i = []) (μ : List ℕ) :
    rowRuns (bit R i) μ = 0 := by
  have : bit R i = fun _ ↦ false := by
    funext x; unfold bit; rw [h]; rfl
  rw [this]
  exact ch31_rowRuns_false μ

public theorem sum_hamming {R : ℕ → List (ℕ × ℕ)} {m H : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) (μ : List ℕ) :
    ∑ j ∈ range (μ.length + 1), hamming R H μ j = 2 * Lt R m μ := by
  unfold hamming
  simp only [length_filter_range, card_filter]
  rw [sum_comm]
  have hrow : ∀ i, ∑ j ∈ range (μ.length + 1),
      (if (cbit R i (tcol μ j) != cbit R i (tcol μ (j + 1))) = true then 1 else 0) =
        2 * rowRuns (bit R i) μ := by
    intro i
    rw [← card_filter, ← card_bd_listPos]
    congr 1
    ext j
    rw [mem_filter, mem_range, mem_bd_listPos_iff]
    constructor
    · rintro ⟨_, h⟩; simpa using h
    · intro h; exact ⟨lt_of_differ h, by simpa using h⟩
  simp only [hrow]
  rw [Lt, mul_sum]
  symm
  refine sum_subset (range_subset_range.mpr hm) fun i hi hni ↦ ?_
  simp [rowRuns_pad (hpad i (by simpa using hni))]

public theorem totalVisits_le {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {m H : ℕ}
    (hpad : ∀ i, m ≤ i → R i = []) (hm : m ≤ 2 ^ H) (μ : List ℕ) :
    totalVisits R H μ ≤ μ.length + 1 + 4 * H * Lt R m μ := by
  unfold totalVisits
  have hv : ∀ j, visits R H H 0 (cid R H H 0 (tcol μ j)) (cid R H H 0 (tcol μ (j + 1))) ≤
      1 + 2 * H * hamming R H μ j := by
    intro j
    have := visits_le hR H le_rfl 0 (by simp) (tcol μ j) (tcol μ (j + 1))
    unfold diffRows blockRows at this
    rwa [zero_mul, ← List.range_eq_range'] at this
  calc ∑ j ∈ range (μ.length + 1), visits R H H 0 (cid R H H 0 (tcol μ j)) (cid R H H 0 (tcol μ (j + 1)))
      ≤ ∑ j ∈ range (μ.length + 1), (1 + 2 * H * hamming R H μ j) := sum_le_sum fun j _ ↦ hv j
    _ = μ.length + 1 + 2 * H * ∑ j ∈ range (μ.length + 1), hamming R H μ j := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, mul_sum]
    _ = μ.length + 1 + 4 * H * Lt R m μ := by rw [sum_hamming hpad hm]; ring

public theorem targetEvents_length {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {m H : ℕ}
    (hpad : ∀ i, m ≤ i → R i = []) (hm : m ≤ 2 ^ H) (μ : List ℕ) :
    (targetEvents R H μ).length = 2 * Lt R m μ := by
  unfold targetEvents
  rw [List.length_flatMap]
  simp only [List.length_map, descend_root hR]
  rw [← sum_hamming hpad hm]
  exact list_sum_range (hamming R H μ) _

end Target

section Bridge

variable {n : ℕ}

@[expose] public def selRows (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (i : ℕ) :
    List (ℕ × ℕ) :=
  match cs[i]? with
  | some v => rowIn v
  | none => []

@[expose] public def tgtList (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) : List ℕ :=
  (restrictOrder ta G).map (localRank so G)

public theorem tgtList_length (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) :
    (tgtList so ta G).length = G.card := by
  rw [tgtList, List.length_map, restrictOrder_length]

public theorem selRows_of_lt (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) {i : ℕ}
    (hi : i < cs.length) : selRows cs rowIn i = rowIn cs[i] := by
  unfold selRows
  rw [List.getElem?_eq_getElem hi]

public theorem selRows_pad (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) :
    ∀ i, cs.length ≤ i → selRows cs rowIn i = [] := by
  intro i hi
  unfold selRows
  rw [List.getElem?_eq_none hi]

public theorem selRows_congr (cs : List (Fin n)) {rowIn rowIn' : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ cs, rowIn v = rowIn' v) : selRows cs rowIn = selRows cs rowIn' := by
  funext i
  by_cases hi : i < cs.length
  · rw [selRows_of_lt _ _ hi, selRows_of_lt _ _ hi, h _ (List.getElem_mem hi)]
  · rw [selRows_pad _ _ i (by omega), selRows_pad _ _ i (by omega)]

public theorem targetRuns_local (cs : List (Fin n)) {rowIn rowIn' : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ cs, rowIn v = rowIn' v) (H : ℕ) (μ : List ℕ) :
    targetRuns (selRows cs rowIn) H μ = targetRuns (selRows cs rowIn') H μ := by
  rw [selRows_congr cs h]

private theorem canonical_nil : CanonicalRuns ([] : List (ℕ × ℕ)) :=
  ⟨by simp, List.Pairwise.nil⟩

public theorem selRows_canonical {cs : List (Fin n)} {rowIn : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ cs, CanonicalRuns (rowIn v)) : ∀ i, CanonicalRuns (selRows cs rowIn i) := by
  intro i
  by_cases hi : i < cs.length
  · rw [selRows_of_lt _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [selRows_pad _ _ i (by omega)]; exact canonical_nil

private theorem listPos_tgtList {so ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {X : Set (Fin n)}
    {runs : List (ℕ × ℕ)} (hloc : LocalRuns so G X runs) (q : Fin n → Bool)
    (hq : ∀ y, q y = true ↔ y ∈ X) :
    listPos (inRuns runs) (tgtList so ta G) = listPos q (restrictOrder ta G) := by
  ext k
  rw [mem_listPos, mem_listPos]
  unfold atPos tgtList
  rw [List.getElem?_map]
  cases hk : (restrictOrder ta G)[k]? with
  | none => rfl
  | some y =>
    have hy : y ∈ G := by
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
      rw [← mem_restrictOrder ta G y, ← hget]
      exact List.getElem_mem hlt
    simp only [Option.map_some, Option.any_some]
    have e : inRuns runs (localRank so G y) = q y := by
      rw [Bool.eq_iff_iff, inRuns_iff, hq, hloc]
      exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
    rw [e]

public theorem targetRuns_runsOk {so ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {cs : List (Fin n)}
    {rowIn : Fin n → List (ℕ × ℕ)} {X : Fin n → Set (Fin n)}
    (hrow : ∀ v ∈ cs, RunsOk31 so G (X v) (rowIn v)) {H : ℕ} (hH : cs.length ≤ 2 ^ H) {i : ℕ}
    (hi : i < cs.length) :
    RunsOk31 ta G (X cs[i]) (targetRuns (selRows cs rowIn) H (tgtList so ta G) i) := by
  classical
  have hR := selRows_canonical (rowIn := rowIn) (fun v hv ↦ (hrow v hv).1)
  obtain ⟨_, _, _, hc, hset, _, hstop⟩ :=
    targetRuns_exact hR (H := H) (i := i) (by omega) (tgtList so ta G)
  set v := cs[i]
  have hv : v ∈ cs := List.getElem_mem hi
  obtain ⟨_, _, hloc⟩ := hrow v hv
  have hXG : ∀ y ∈ X v, y ∈ G := by
    intro y hy; rw [hloc] at hy; exact hy.1
  set q : Fin n → Bool := fun y ↦ decide (y ∈ X v)
  have hq : ∀ y, q y = true ↔ y ∈ X v := fun y ↦ by simp [q]
  have hbit : bit (selRows cs rowIn) i = inRuns (rowIn v) := by
    funext x; unfold bit; rw [selRows_of_lt _ _ hi]
  rw [hbit, listPos_tgtList hloc q hq] at hset
  obtain ⟨runs, hcr, hst, hlr, _⟩ := exists_localRuns_canonical ta G q
  have hXq : ((G : Set (Fin n)) ∩ {x | q x = true}) = X v := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, hq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hXG y h, h⟩⟩
  rw [hXq] at hlr
  have hrs := runSet_eq_listPos_restrictOrder q (fun x _ ↦ hq x) hlr hst
  have heq := canonical_eq_of_runSet_eq hc hcr (by rw [hset, hrs])
  rw [tgtList_length] at hstop
  exact ⟨hc, fun x hx ↦ hstop x hx, heq ▸ hlr⟩

private theorem sum_range_list (cs : List (Fin n)) (f : Fin n → ℕ) :
    ∀ F : ℕ → ℕ, (∀ i (hi : i < cs.length), F i = f cs[i]) →
      ∑ i ∈ range cs.length, F i = (cs.map f).sum := by
  induction cs with
  | nil => intro F _; simp
  | cons v cs ih =>
    intro F hF
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    congr 1
    · exact hF 0 (by simp)
    · exact ih (fun i ↦ F (i + 1)) fun i hi ↦ hF (i + 1) (by simp; omega)

private theorem cs33_sum (L : StaticData74 n) (I : Finset (Fin n)) (f : Fin n → ℕ) :
    ((cs33 L I).map f).sum = ∑ v ∈ I, f v := by
  classical
  have ht : (cs33 L I).toFinset = I := by
    ext v; rw [List.mem_toFinset, mem_cs33]
  rw [← List.sum_toFinset f (cs33_nodup L I), ht]

public theorem cs33_length (L : StaticData74 n) (I : Finset (Fin n)) : (cs33 L I).length = I.card := by
  classical
  have ht : (cs33 L I).toFinset = I := by
    ext v; rw [List.mem_toFinset, mem_cs33]
  rw [← List.toFinset_card_of_nodup (cs33_nodup L I), ht]

public theorem conv37_math (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (H : ℕ) (hH : I.card ≤ 2 ^ H)
    (hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    (∀ i (hi : i < (cs33 L I).length),
      RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f (cs33 L I)[i])
        (targetRuns (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)) i)) ∧
    Ls (selRows (cs33 L I) rowIn) (cs33 L I).length = ∑ v ∈ I, ch31Runs ctx L j p f so v ∧
    Lt (selRows (cs33 L I) rowIn) (cs33 L I).length (tgtList so ta (pieceGround74 ctx L p)) =
      ∑ v ∈ I, ch31Runs ctx L j p f ta v ∧
    treeRecords (selRows (cs33 L I) rowIn) H ≤
      2 * (H + 1) * ∑ v ∈ I, ch31Runs ctx L j p f so v ∧
    (∀ h, h + 1 ≤ H → (dictAt (selRows (cs33 L I) rowIn) H h).card ≤
      1 + 2 * ∑ v ∈ I, ch31Runs ctx L j p f so v) ∧
    totalVisits (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)) ≤
      (pieceGround74 ctx L p).card + 1 + 4 * H * ∑ v ∈ I, ch31Runs ctx L j p f ta v ∧
    (targetEvents (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p))).length =
      2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v := by
  set G := pieceGround74 ctx L p
  set cs := cs33 L I
  set R := selRows cs rowIn
  set μ := tgtList so ta G
  have hlen : cs.length ≤ 2 ^ H := by rw [cs33_length]; exact hH
  have hrow : ∀ v ∈ cs, RunsOk31 so G (clipRow74 ctx L j p f v) (rowIn v) := by
    intro v hv
    have hvI : v ∈ I := (mem_cs33 L I v).mp hv
    exact ⟨(hcan v hvI).1, (hcan v hvI).2, hloc v hvI⟩
  have hR : ∀ i, CanonicalRuns (R i) := selRows_canonical fun v hv ↦ (hrow v hv).1
  have hpad : ∀ i, cs.length ≤ i → R i = [] := selRows_pad cs rowIn
  have hok : ∀ i (hi : i < cs.length),
      RunsOk31 ta G (clipRow74 ctx L j p f cs[i]) (targetRuns R H μ i) :=
    fun i hi ↦ targetRuns_runsOk hrow hlen hi
  have hLs : Ls R cs.length = ∑ v ∈ I, ch31Runs ctx L j p f so v := by
    rw [Ls, sum_range_list cs (fun v ↦ ch31Runs ctx L j p f so v), cs33_sum]
    intro i hi
    rw [show R i = rowIn cs[i] from selRows_of_lt cs rowIn hi]
    exact ch31_length_eq ctx L j p f so cs[i] (hrow _ (List.getElem_mem hi))
  have hLt : Lt R cs.length μ = ∑ v ∈ I, ch31Runs ctx L j p f ta v := by
    rw [Lt, sum_range_list cs (fun v ↦ ch31Runs ctx L j p f ta v), cs33_sum]
    intro i hi
    have e := (targetRuns_exact hR (H := H) (i := i) (by omega) μ).2.2.2.2.2.1
    rw [← e]
    exact ch31_length_eq ctx L j p f ta cs[i] (hok i hi)
  refine ⟨hok, hLs, hLt, ?_, ?_, ?_, ?_⟩
  · rw [← hLs]; exact treeRecords_le hpad hlen
  · intro h hh; rw [← hLs]; exact dictAt_card_le hpad hlen hh
  · rw [← hLt, ← tgtList_length so ta G]; exact totalVisits_le hR hpad hlen μ
  · rw [← hLt]; exact targetEvents_length hR hpad hlen μ

public theorem conv37_math_spec35 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (H : ℕ) (hH : I.card ≤ 2 ^ H) (hI : I ⊆ L.piece p)
    (hcan : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    (∀ i (hi : i < (cs33 L I).length),
      RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f (cs33 L I)[i])
        (targetRuns (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)) i)) ∧
    treeRecords (selRows (cs33 L I) rowIn) H ≤
      2 * (H + 1) * ∑ v ∈ I, ch31Runs ctx L j p f so v ∧
    totalVisits (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)) ≤
      (pieceGround74 ctx L p).card + 1 + 4 * H * ∑ v ∈ I, ch31Runs ctx L j p f ta v ∧
    (pieceGround74 ctx L p).card + ∑ v ∈ I, ch31Runs ctx L j p f so v +
        ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ legPieceCost33 ctx L raw j p f I so ta := by
  obtain ⟨h1, _, _, h4, _, h6, _⟩ := conv37_math ctx L j p f so ta I rowIn H hH
    (fun v hv ↦ hcan v (hI hv)) hloc
  refine ⟨h1, h4, h6, ?_⟩
  unfold legPieceCost33
  omega

end Bridge

section Control

public theorem allOnes_records_le {m H N : ℕ} (hm : m ≤ 2 ^ H) :
    treeRecords (fun i ↦ if i < m then [(0, N)] else []) H ≤ 2 * (H + 1) * m := by
  have hLs : Ls (fun i ↦ if i < m then [(0, N)] else []) m = m := by
    unfold Ls
    rw [sum_congr rfl (g := fun _ ↦ 1) fun i hi ↦ by simp [mem_range.mp hi]]
    simp
  have := treeRecords_le (R := fun i ↦ if i < m then [(0, N)] else []) (m := m)
    (fun i hi ↦ by simp [show ¬ i < m by omega]) hm
  rwa [hLs] at this

end Control

#print axioms look_eq_lastLe
#print axioms look_leafEv
#print axioms leafEv_length
#print axioms leafEv_strictPos
#print axioms look_mergeEv
#print axioms mergeEv_length_le
#print axioms mergeEv_strictPos
#print axioms naive_merge_phantom
#print axioms canonical_ranking
#print axioms rnk_lt_rnk
#print axioms cid_eq_iff
#print axioms cid_eq_zero_iff
#print axioms unrk_cid
#print axioms lvl_length_succ_le
#print axioms level_records_le
#print axioms treeRecords_le
#print axioms dictAt_card_le
#print axioms treeRecords_lt
#print axioms descend_eq
#print axioms visits_le
#print axioms descend_root
#print axioms targetRuns_exact
#print axioms sum_hamming
#print axioms totalVisits_le
#print axioms targetEvents_length
#print axioms selRows_congr
#print axioms targetRuns_local
#print axioms targetRuns_runsOk
#print axioms conv37_math
#print axioms conv37_math_spec35
#print axioms allOnes_records_le

end BeyondImp037ConvMath
