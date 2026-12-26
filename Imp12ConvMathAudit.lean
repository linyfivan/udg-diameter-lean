module

public import Imp03SubGroundAudit
public import Runs74UnionAudit
public import Order74SortAudit
public import Section74ShatterAudit

namespace ImproveAudit

open Finset BaselineAudit
open scoped symmDiff

public theorem eq_sort_of_sorted {l : List ℕ} {K : Finset ℕ} (hs : l.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l ↔ x ∈ K) : l = K.sort := by
  have hnd : l.Nodup := hs.imp (fun h => ne_of_lt h)
  have hperm : l.Perm K.sort := by
    refine List.perm_of_nodup_nodup_toFinset_eq hnd (sort_nodup _ _) ?_
    ext x
    rw [List.mem_toFinset, List.mem_toFinset, mem_sort, hm]
  exact List.Perm.eq_of_pairwise (le := fun a b : ℕ => a ≤ b)
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (hs.imp (fun h => le_of_lt h))
    (pairwise_sort _ _) hperm

section M1

@[expose] public def runEndpoints (runs : List (ℕ × ℕ)) : List ℕ :=
  runs.flatMap (fun r => [r.1, r.2])

@[simp] public theorem runEndpoints_nil : runEndpoints [] = [] := rfl

@[simp] public theorem runEndpoints_cons (r : ℕ × ℕ) (runs : List (ℕ × ℕ)) :
    runEndpoints (r :: runs) = r.1 :: r.2 :: runEndpoints runs := rfl

public theorem mem_runEndpoints {runs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ runEndpoints runs ↔ ∃ r ∈ runs, x = r.1 ∨ x = r.2 := by
  induction runs with
  | nil => simp
  | cons r rs ih =>
    rw [runEndpoints_cons, List.mem_cons, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨r', hr', h⟩)
      · exact ⟨r, List.mem_cons_self, Or.inl h⟩
      · exact ⟨r, List.mem_cons_self, Or.inr h⟩
      · exact ⟨r', List.mem_cons_of_mem _ hr', h⟩
    · rintro ⟨r', hr', h⟩
      rcases List.mem_cons.mp hr' with e | e
      · subst e; tauto
      · exact Or.inr (Or.inr ⟨r', e, h⟩)

public theorem runEndpoints_length (runs : List (ℕ × ℕ)) :
    (runEndpoints runs).length = 2 * runs.length := by
  induction runs with
  | nil => rfl
  | cons r rs ih => rw [runEndpoints_cons, List.length_cons, List.length_cons, ih,
      List.length_cons]; ring

public theorem runEndpoints_sorted {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) :
    (runEndpoints runs).Pairwise (· < ·) := by
  obtain ⟨pos, sep⟩ := hc
  induction runs with
  | nil => simp
  | cons r rs ih =>
    rw [List.pairwise_cons] at sep
    have posr := pos r List.mem_cons_self
    have pos' : ∀ x ∈ rs, x.1 < x.2 := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have after : ∀ y ∈ runEndpoints rs, r.2 < y := by
      intro y hy
      obtain ⟨r', hr', e | e⟩ := mem_runEndpoints.mp hy
      · rw [e]; exact sep.1 r' hr'
      · rw [e]; have := sep.1 r' hr'; have := pos' r' hr'; omega
    rw [runEndpoints_cons, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, after, ih pos' sep.2⟩
    intro y hy
    rcases List.mem_cons.mp hy with e | e
    · rw [e]; exact posr
    · have := after y e; omega

public theorem runEndpoints_nodup {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) :
    (runEndpoints runs).Nodup :=
  (runEndpoints_sorted hc).imp (fun h => ne_of_lt h)

private theorem run_eq_of_meet {runs : List (ℕ × ℕ)}
    (sep : runs.Pairwise (fun a b ↦ a.2 < b.1)) {r r' : ℕ × ℕ} (hr : r ∈ runs)
    (hr' : r' ∈ runs) (h1 : r'.1 ≤ r.2) (h2 : r.1 ≤ r'.2) : r = r' := by
  induction runs with
  | nil => simp at hr
  | cons a l ih =>
    rw [List.pairwise_cons] at sep
    rcases List.mem_cons.mp hr with e | e <;> rcases List.mem_cons.mp hr' with e' | e'
    · rw [e, e']
    · subst e; have := sep.1 r' e'; omega
    · subst e'; have := sep.1 r e; omega
    · exact ih sep.2 e e'

public theorem bd_eq_runEndpoints {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    bd S = (runEndpoints runs).toFinset := by
  have hmem : ∀ x, x ∈ S ↔ ∃ r ∈ runs, r.1 ≤ x ∧ x < r.2 := fun x => by
    rw [← Finset.mem_coe, ← hs]; rfl
  ext x
  rw [mem_bd, List.mem_toFinset, mem_runEndpoints]
  unfold PrevIn
  constructor
  · intro h
    by_cases hx : x ∈ S
    · have np : ¬ (0 < x ∧ x - 1 ∈ S) := fun hp => h ⟨fun _ => hp, fun _ => hx⟩
      obtain ⟨r, hr, lo, hi⟩ := (hmem x).mp hx
      refine ⟨r, hr, Or.inl ?_⟩
      by_contra hne
      exact np ⟨by omega, (hmem _).mpr ⟨r, hr, by omega, by omega⟩⟩
    · have hp : 0 < x ∧ x - 1 ∈ S := by tauto
      obtain ⟨r, hr, lo, hi⟩ := (hmem _).mp hp.2
      refine ⟨r, hr, Or.inr ?_⟩
      by_contra hne
      exact hx ((hmem x).mpr ⟨r, hr, by omega, by omega⟩)
  · rintro ⟨r, hr, e | e⟩
    · have pos := hc.1 r hr
      have xS : x ∈ S := (hmem x).mpr ⟨r, hr, by omega, by omega⟩
      have np : ¬ (0 < x ∧ x - 1 ∈ S) := by
        rintro ⟨h0, hp⟩
        obtain ⟨r', hr', lo, hi⟩ := (hmem _).mp hp
        have := run_eq_of_meet hc.2 hr hr' (by omega) (by omega)
        subst this; omega
      tauto
    · have pos := hc.1 r hr
      have nx : x ∉ S := by
        intro hx
        obtain ⟨r', hr', lo, hi⟩ := (hmem x).mp hx
        have := run_eq_of_meet hc.2 hr hr' (by omega) (by omega)
        subst this; omega
      have hp : 0 < x ∧ x - 1 ∈ S := ⟨by omega, (hmem _).mpr ⟨r, hr, by omega, by omega⟩⟩
      tauto

public theorem runEndpoints_eq_sort {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    runEndpoints runs = (bd S).sort :=
  eq_sort_of_sorted (runEndpoints_sorted hc) fun x => by
    rw [bd_eq_runEndpoints hc hs, List.mem_toFinset]

public theorem oddPart_runEndpoints {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    oddPart (runEndpoints runs) = bd S := by
  rw [oddPart_of_nodup (runEndpoints_nodup hc), bd_eq_runEndpoints hc hs]

public theorem canonical_stop_le {runs : List (ℕ × ℕ)} {S : Finset ℕ} {G : ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) (hS : S ⊆ range G) :
    ∀ r ∈ runs, r.2 ≤ G := by
  intro r hr
  have pos := hc.1 r hr
  have : r.2 - 1 ∈ S := by
    rw [← Finset.mem_coe, ← hs]; exact ⟨r, hr, by omega, by omega⟩
  have := mem_range.mp (hS this)
  omega

end M1

#print axioms runEndpoints_sorted
#print axioms bd_eq_runEndpoints
#print axioms runEndpoints_eq_sort
#print axioms oddPart_runEndpoints
#print axioms canonical_stop_le

section M5

private theorem gapAfter_le' {S : Finset ℕ} {s e : ℕ} (hs : s ≤ e) (he : e ∉ S) :
    gapAfter S s ≤ e := by
  by_contra h
  exact he (mem_of_lt_gapAfter hs (by omega))

public theorem mem_sortedRuns {S : Finset ℕ} {r : ℕ × ℕ} :
    r ∈ (starts S).sort.map (fun s => (s, gapAfter S s)) ↔ r ∈ canonicalRuns S := by
  unfold canonicalRuns
  simp only [List.mem_map, mem_sort, mem_toList]

public theorem sortedRuns_canonical (S : Finset ℕ) :
    CanonicalRuns ((starts S).sort.map (fun s => (s, gapAfter S s))) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have sS := (mem_starts.mp ((mem_sort _).mp hs)).1
    obtain ⟨g1, g2⟩ := gapAfter_spec S s
    show s < gapAfter S s
    rcases Nat.lt_or_ge s (gapAfter S s) with h | h
    · exact h
    · have e : gapAfter S s = s := by omega
      rw [e] at g2
      exact absurd sS g2
  · refine List.pairwise_map.mpr ?_
    have hlt : (starts S).sort.Pairwise (fun a b => a < b) :=
      ((pairwise_sort (starts S) _).and (sort_nodup (starts S) _)).imp
        fun h => lt_of_le_of_ne h.1 h.2
    refine hlt.imp_of_mem fun {s t} _ ht hst => ?_
    obtain ⟨tS, tp⟩ := mem_starts.mp ((mem_sort _).mp ht)
    have tm : t - 1 ∉ S := fun h => tp ⟨by omega, h⟩
    show gapAfter S s < t
    have := gapAfter_le' (S := S) (show s ≤ t - 1 by omega) tm
    omega

public theorem runSet_sortedRuns (S : Finset ℕ) :
    runSet ((starts S).sort.map (fun s => (s, gapAfter S s))) = (S : Set ℕ) := by
  ext x
  show (∃ r ∈ (starts S).sort.map (fun s => (s, gapAfter S s)), r.1 ≤ x ∧ x < r.2) ↔ x ∈ S
  rw [canonicalRuns_covers S x]
  simp only [mem_sortedRuns]

public theorem sortedRuns_stop_le {S : Finset ℕ} {G : ℕ} (hS : S ⊆ range G) :
    ∀ r ∈ (starts S).sort.map (fun s => (s, gapAfter S s)), r.2 ≤ G :=
  canonical_stop_le (sortedRuns_canonical S) (runSet_sortedRuns S) hS

public theorem canonicalRuns_order_matters :
    CanonicalRuns [(0, 1), (2, 3)] ∧ ¬ CanonicalRuns [(2, 3), (0, 1)] ∧
      ∀ r, r ∈ [(0, 1), (2, 3)] ↔ r ∈ [((2 : ℕ), (3 : ℕ)), (0, 1)] := by
  refine ⟨⟨by decide, by decide⟩, fun h => ?_, fun r => by simp [or_comm]⟩
  have := h.2
  simp at this

end M5

section M2

@[expose] public def pairUp : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

@[simp] public theorem pairUp_nil : pairUp [] = [] := rfl

@[simp] public theorem pairUp_cons_cons (a b : ℕ) (rest : List ℕ) :
    pairUp (a :: b :: rest) = (a, b) :: pairUp rest := rfl

public theorem pairUp_runEndpoints (runs : List (ℕ × ℕ)) : pairUp (runEndpoints runs) = runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih => rw [runEndpoints_cons, pairUp_cons_cons, ih]

public theorem pairUp_sort_bd (S : Finset ℕ) :
    pairUp (bd S).sort = (starts S).sort.map (fun s => (s, gapAfter S s)) := by
  rw [← runEndpoints_eq_sort (sortedRuns_canonical S) (runSet_sortedRuns S), pairUp_runEndpoints]

public theorem decode_bd {E : List ℕ} {S : Finset ℕ} (hs : E.Pairwise (· < ·))
    (hm : ∀ x, x ∈ E ↔ x ∈ bd S) :
    pairUp E = (starts S).sort.map (fun s => (s, gapAfter S s)) ∧
      CanonicalRuns (pairUp E) ∧ runSet (pairUp E) = (S : Set ℕ) ∧
      (pairUp E).length = (starts S).card ∧
      (∀ r, r ∈ pairUp E ↔ r ∈ canonicalRuns S) := by
  have hE : pairUp E = (starts S).sort.map (fun s => (s, gapAfter S s)) := by
    rw [eq_sort_of_sorted hs hm, pairUp_sort_bd]
  rw [hE]
  refine ⟨rfl, sortedRuns_canonical S, runSet_sortedRuns S, by simp, fun r => mem_sortedRuns⟩

end M2

#print axioms sortedRuns_canonical
#print axioms runSet_sortedRuns
#print axioms sortedRuns_stop_le
#print axioms canonicalRuns_order_matters
#print axioms pairUp_runEndpoints
#print axioms pairUp_sort_bd
#print axioms decode_bd

section M3

@[expose] public def denseCount (ks : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => denseCount ks r + if ks (r + 1) = ks r then 0 else 1

private theorem denseCount_succ_eq_card {ks : ℕ → ℕ} {k : ℕ}
    (hmono : ∀ t t', t ≤ t' → t' < k → ks t ≤ ks t') :
    ∀ r, r < k → denseCount ks r + 1 = ((range (r + 1)).image ks).card
  | 0, _ => by simp [denseCount]
  | r + 1, hr => by
    have ih := denseCount_succ_eq_card hmono r (by omega)
    rw [range_add_one (n := r + 1), image_insert, denseCount]
    by_cases e : ks (r + 1) = ks r
    · have hin : ks (r + 1) ∈ (range (r + 1)).image ks :=
        mem_image.mpr ⟨r, mem_range.mpr (by omega), e.symm⟩
      rw [insert_eq_of_mem hin]
      simp only [e, ↓reduceIte]
      omega
    · have hnot : ks (r + 1) ∉ (range (r + 1)).image ks := by
        intro h
        obtain ⟨t, ht, he⟩ := mem_image.mp h
        have t_le := mem_range.mp ht
        have a1 := hmono t r (by omega) (by omega)
        have a2 := hmono r (r + 1) (by omega) hr
        exact e (by omega)
      rw [card_insert_of_notMem hnot]
      simp only [e, ↓reduceIte]
      omega

public theorem denseCount_eq_card {ks : ℕ → ℕ} {k : ℕ}
    (hmono : ∀ t t', t ≤ t' → t' < k → ks t ≤ ks t') {r : ℕ} (hr : r < k) :
    denseCount ks r = (((range k).image ks).filter (· < ks r)).card := by
  have h1 := denseCount_succ_eq_card hmono r hr
  have hset : (range (r + 1)).image ks =
      insert (ks r) (((range k).image ks).filter (· < ks r)) := by
    ext v
    simp only [mem_image, mem_range, mem_insert, mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := hmono t r (by omega) hr
      rcases Nat.eq_or_lt_of_le this with e | e
      · exact Or.inl e
      · exact Or.inr ⟨⟨t, by omega, rfl⟩, e⟩
    · rintro (rfl | ⟨⟨t, ht, rfl⟩, lt⟩)
      · exact ⟨r, by omega, rfl⟩
      · refine ⟨t, ?_, rfl⟩
        by_contra hle
        have := hmono r t (by omega) ht
        omega
  rw [hset, card_insert_of_notMem (by simp)] at h1
  omega

public theorem stableOrder_keys_mono {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) :
    ∀ t t', t ≤ t' → t' < k → key (ord.getD t 0) ≤ key (ord.getD t' 0) := by
  intro t t' htt ht'
  have hlen := h.length
  rcases Nat.eq_or_lt_of_le htt with e | e
  · rw [e]
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have := List.pairwise_iff_getElem.mp h.2 t t' (by omega) (by omega) e
    unfold StableBefore at this
    omega

public theorem stableOrder_image_keys {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) :
    (range k).image (fun t => key (ord.getD t 0)) = (range k).image key := by
  have hlen := h.length
  ext v
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact ⟨ord[t], List.mem_range.mp (h.1.mem_iff.mp (List.getElem_mem _)), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp (h.1.mem_iff.mpr (List.mem_range.mpr hi))
    exact ⟨t, by omega, by rw [List.getD_eq_getElem _ _ ht, he]⟩

public theorem dense_eq_card {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord)
    {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t => key (ord.getD t 0)) r) :
    ∀ i, i < k → J i = (((range k).image key).filter (· < key i)).card := by
  intro i hi
  have hlen := h.length
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp (h.1.mem_iff.mpr (List.mem_range.mpr hi))
  rw [← he, hJ t ht, denseCount_eq_card (stableOrder_keys_mono h) (by omega),
    stableOrder_image_keys h, List.getD_eq_getElem _ _ ht]

private theorem card_filter_lt_lt {K : Finset ℕ} {u v : ℕ} (hu : u ∈ K) (huv : u < v) :
    (K.filter (· < u)).card < (K.filter (· < v)).card := by
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · have := hsub (mem_filter.mpr ⟨hu, huv⟩)
    rw [mem_filter] at this
    exact lt_irrefl _ this.2

public theorem dense_lt_iff {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord)
    {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t => key (ord.getD t 0)) r)
    {i j : ℕ} (hi : i < k) (hj : j < k) : J i < J j ↔ key i < key j := by
  rw [dense_eq_card h hJ i hi, dense_eq_card h hJ j hj]
  have mi : key i ∈ (range k).image key := mem_image_of_mem _ (mem_range.mpr hi)
  have mj : key j ∈ (range k).image key := mem_image_of_mem _ (mem_range.mpr hj)
  constructor
  · intro hlt
    by_contra hle
    rcases Nat.eq_or_lt_of_le (not_lt.mp hle) with e | e
    · rw [e] at hlt; exact lt_irrefl _ hlt
    · exact absurd (card_filter_lt_lt mj e) (not_lt.mpr hlt.le)
  · exact card_filter_lt_lt mi

public theorem dense_eq_iff {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord)
    {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t => key (ord.getD t 0)) r)
    {i j : ℕ} (hi : i < k) (hj : j < k) : J i = J j ↔ key i = key j := by
  have a := dense_lt_iff h hJ hi hj
  have b := dense_lt_iff h hJ hj hi
  omega

public theorem dense_lt_card {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord)
    {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t => key (ord.getD t 0)) r)
    {i : ℕ} (hi : i < k) : J i < ((range k).image key).card := by
  rw [dense_eq_card h hJ i hi]
  refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
  have := hsub (mem_image_of_mem _ (mem_range.mpr hi))
  rw [mem_filter] at this
  exact lt_irrefl _ this.2

public theorem dense_lt {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord)
    {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t => key (ord.getD t 0)) r)
    {i : ℕ} (hi : i < k) : J i < k :=
  (dense_lt_card h hJ hi).trans_le (card_image_le.trans (card_range k).le)

public theorem pack_eq_iff {s hi lo hi' lo' : ℕ} (hlo : lo < s) (hlo' : lo' < s) :
    hi * s + lo = hi' * s + lo' ↔ hi = hi' ∧ lo = lo' := by
  constructor
  · intro e
    have d1 : (hi * s + lo) / s = hi := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlo, zero_add]
    have d2 : (hi' * s + lo') / s = hi' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlo', zero_add]
    have : hi = hi' := by rw [← d1, ← d2, e]
    subst this
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[expose] public def pairKey (I : ℕ → ℕ → ℕ) (B s t : ℕ) : ℕ :=
  I (t / B) (2 * (t % B)) * s + I (t / B) (2 * (t % B) + 1)

public theorem pairIds_sep {Q B s : ℕ} {I : ℕ → ℕ → ℕ} (hI : ∀ a < Q, ∀ o < 2 * B, I a o < s)
    {J : ℕ → ℕ}
    (hJ : ∀ i j, i < Q * B → j < Q * B → (J i = J j ↔ pairKey I B s i = pairKey I B s j))
    {a a' o o' : ℕ} (ha : a < Q) (ha' : a' < Q) (ho : o < B) (ho' : o' < B) :
    J (a * B + o) = J (a' * B + o') ↔
      (I a (2 * o), I a (2 * o + 1)) = (I a' (2 * o'), I a' (2 * o' + 1)) := by
  have slot : ∀ c p, c < Q → p < B → c * B + p < Q * B := fun c p hc hp => by
    have : (c + 1) * B ≤ Q * B := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at this; omega
  have dv : ∀ c p, p < B → (c * B + p) / B = c := fun c p hp => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]
  have md : ∀ c p, p < B → (c * B + p) % B = p := fun c p hp => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  rw [hJ _ _ (slot a o ha ho) (slot a' o' ha' ho'), pairKey, pairKey, dv a o ho, dv a' o' ho',
    md a o ho, md a' o' ho', pack_eq_iff (hI a ha _ (by omega)) (hI a' ha' _ (by omega)),
    Prod.mk.injEq]

end M3

#print axioms denseCount_eq_card
#print axioms dense_eq_card
#print axioms dense_lt_iff
#print axioms dense_eq_iff
#print axioms dense_lt_card
#print axioms dense_lt
#print axioms pack_eq_iff
#print axioms pairIds_sep

section M4

public theorem pack_div {W s i : ℕ} (hi : i < W) : (s * W + i) / W = s := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

public theorem pack_mod {W s i : ℕ} (hi : i < W) : (s * W + i) % W = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

public theorem pack_div_mod (W x : ℕ) : x / W * W + x % W = x := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod x W

public theorem pack_lt_pack_iff {W s s' i i' : ℕ} (hi : i < W) (hi' : i' < W) :
    s * W + i < s' * W + i' ↔ s < s' ∨ (s = s' ∧ i < i') := by
  constructor
  · intro h
    rcases lt_trichotomy s s' with e | e | e
    · exact Or.inl e
    · subst e; exact Or.inr ⟨rfl, by omega⟩
    · have : (s' + 1) * W ≤ s * W := Nat.mul_le_mul_right _ e
      rw [Nat.succ_mul] at this; omega
  · rintro (e | ⟨rfl, e⟩)
    · have : (s + 1) * W ≤ s' * W := Nat.mul_le_mul_right _ e
      rw [Nat.succ_mul] at this; omega
    · omega

@[expose] public def rowSlice (W s : ℕ) (K : Finset ℕ) : Finset ℕ :=
  (K.filter (fun x => x / W = s)).image (· % W)

@[expose] public def rowList (W s : ℕ) (l : List ℕ) : List ℕ :=
  (l.filter (fun x => x / W = s)).map (· % W)

@[expose] public def packRow (W s : ℕ) (es : List ℕ) : List ℕ := es.map (fun i => s * W + i)

public theorem mem_rowSlice {W s i : ℕ} {K : Finset ℕ} (hW : 0 < W) :
    i ∈ rowSlice W s K ↔ i < W ∧ s * W + i ∈ K := by
  unfold rowSlice
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    refine ⟨Nat.mod_lt _ hW, ?_⟩
    rw [← hd, pack_div_mod]; exact hx
  · rintro ⟨hi, hK⟩
    exact ⟨s * W + i, ⟨hK, pack_div hi⟩, pack_mod hi⟩

public theorem count_rowList {W s i : ℕ} (hi : i < W) (l : List ℕ) :
    (rowList W s l).count i = l.count (s * W + i) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold rowList at ih ⊢
    rw [List.filter_cons, List.count_cons]
    by_cases hx : x / W = s
    · have hxe : x = s * W + x % W := by rw [← hx, pack_div_mod]
      simp only [hx, decide_true, ↓reduceIte, List.map_cons, List.count_cons, ih]
      congr 1
      by_cases e : x % W = i
      · have : x = s * W + i := by rw [← e]; exact hxe
        simp [this, Nat.mod_eq_of_lt hi]
      · have : x ≠ s * W + i := fun h => e (by rw [h, pack_mod hi])
        simp [e, this]
    · have : x ≠ s * W + i := fun h => hx (by rw [h, pack_div hi])
      simp [hx, this, ih]

public theorem mem_rowList_lt {W s i : ℕ} {l : List ℕ} (hW : 0 < W) (h : i ∈ rowList W s l) :
    i < W := by
  unfold rowList at h
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt _ hW

public theorem oddPart_perm {l l' : List ℕ} (h : l.Perm l') : oddPart l = oddPart l' := by
  ext i
  rw [mem_oddPart, mem_oddPart, h.count_eq]

public theorem rowSlice_oddPart {W : ℕ} (hW : 0 < W) (s : ℕ) (l : List ℕ) :
    rowSlice W s (oddPart l) = oddPart (rowList W s l) := by
  ext i
  rw [mem_rowSlice hW, mem_oddPart, mem_oddPart]
  constructor
  · rintro ⟨hi, h⟩
    rw [count_rowList hi]; exact h
  · intro h
    have hi : i < W := mem_rowList_lt hW
      (List.count_pos_iff.mp (show 0 < (rowList W s l).count i by omega))
    rw [count_rowList hi] at h
    exact ⟨hi, h⟩

public theorem rowList_append (W s : ℕ) (l₁ l₂ : List ℕ) :
    rowList W s (l₁ ++ l₂) = rowList W s l₁ ++ rowList W s l₂ := by
  simp [rowList, List.filter_append]

public theorem rowList_packRow {W s t : ℕ} {es : List ℕ} (hes : ∀ e ∈ es, e < W) :
    rowList W s (packRow W t es) = if t = s then es else [] := by
  induction es with
  | nil => simp [rowList, packRow]
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have ih := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    unfold rowList packRow at ih ⊢
    rw [List.map_cons, List.filter_cons, pack_div he]
    by_cases hts : t = s
    · simp only [hts, decide_true, ↓reduceIte, List.map_cons, pack_mod he] at ih ⊢
      rw [ih]
    · simp only [hts, decide_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

public theorem rowList_rows {W m s : ℕ} {X : ℕ → List ℕ} (hX : ∀ t, ∀ e ∈ X t, e < W) :
    rowList W s ((List.range m).flatMap (fun t => packRow W t (X t))) =
      if s < m then X s else [] := by
  induction m with
  | zero => simp [rowList]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, rowList_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, rowList_packRow (hX m)]
    by_cases h1 : s < m
    · have : m ≠ s := by omega
      simp [h1, this, show s < m + 1 by omega]
    · by_cases h2 : m = s
      · subst h2; simp
      · have : ¬ s < m + 1 := by omega
        simp [h1, h2, this]

public theorem rowSlice_oddPart_rows {W m s : ℕ} {X : ℕ → List ℕ} {l : List ℕ} (hW : 0 < W)
    (hX : ∀ t, ∀ e ∈ X t, e < W)
    (hperm : l.Perm ((List.range m).flatMap (fun t => packRow W t (X t)))) (hs : s < m) :
    rowSlice W s (oddPart l) = oddPart (X s) := by
  rw [oddPart_perm hperm, rowSlice_oddPart hW, rowList_rows hX]
  simp only [hs, ↓reduceIte]

public theorem rowSlice_oddPart_two {W m s : ℕ} {P R : ℕ → List ℕ} {l : List ℕ} (hW : 0 < W)
    (hP : ∀ t, ∀ e ∈ P t, e < W) (hR : ∀ t, ∀ e ∈ R t, e < W)
    (hperm : l.Perm ((List.range m).flatMap (fun t => packRow W t (P t)) ++
      (List.range m).flatMap (fun t => packRow W t (R t)))) (hs : s < m) :
    rowSlice W s (oddPart l) = oddPart (P s) ∆ oddPart (R s) := by
  have hX : ∀ t, ∀ e ∈ P t ++ R t, e < W := fun t e he => by
    rcases List.mem_append.mp he with h | h
    · exact hP t e h
    · exact hR t e h
  have hp : l.Perm ((List.range m).flatMap (fun t => packRow W t (P t ++ R t))) := by
    refine hperm.trans ?_
    have : (fun t => packRow W t (P t ++ R t)) =
        (fun t => packRow W t (P t) ++ packRow W t (R t)) := by
      funext t; simp [packRow]
    rw [this]
    exact List.flatMap_append_perm _ _ _
  rw [rowSlice_oddPart_rows hW hX hp hs, oddPart_append]

public theorem step4_rowSlice {α : Type*} [DecidableEq α] {σ : ℕ → α} {N : ℕ} {pr : α → α}
    {F : ℕ → Finset α} {W m s : ℕ} {P : ℕ → List ℕ} {runs : ℕ → List (ℕ × ℕ)} {l : List ℕ}
    (hW : 0 < W) (hP : ∀ t, ∀ e ∈ P t, e < W) (hR : ∀ t, ∀ e ∈ runEndpoints (runs t), e < W)
    (hperm : l.Perm ((List.range m).flatMap (fun t => packRow W t (P t)) ++
      (List.range m).flatMap (fun t => packRow W t (runEndpoints (runs t))))) (hs : s < m)
    (hPnd : (P s).Nodup) (hPm : ∀ x, x ∈ P s ↔ x ∈ bd (predPos σ N pr (F s)))
    (hc : CanonicalRuns (runs s)) (hset : runSet (runs s) = (exactPos σ N (F s) : Set ℕ)) :
    rowSlice W s (oddPart l) = bd (excPos σ N pr (F s)) := by
  rw [rowSlice_oddPart_two hW hP hR hperm hs, oddPart_of_nodup hPnd, oddPart_runEndpoints hc hset,
    bd_excPos]
  congr 1
  ext x
  rw [List.mem_toFinset, hPm]

public theorem rowList_sorted {W s : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    (rowList W s l).Pairwise (· < ·) := by
  unfold rowList
  rw [List.pairwise_map]
  refine (List.Pairwise.filter _ h).imp_of_mem ?_
  intro x y hx hy hxy
  have dx := of_decide_eq_true (List.mem_filter.mp hx).2
  have dy := of_decide_eq_true (List.mem_filter.mp hy).2
  have ex := pack_div_mod W x
  have ey := pack_div_mod W y
  rw [dx] at ex
  rw [dy] at ey
  omega

public theorem decode_row {W s : ℕ} {l O : List ℕ} {T : Finset ℕ} (hW : 0 < W)
    (hO : O.Pairwise (· < ·))
    (hOm : ∀ x, x ∈ O ↔ x ∈ oddPart l) (hrow : rowSlice W s (oddPart l) = bd T) :
    pairUp (rowList W s O) = (starts T).sort.map (fun p => (p, gapAfter T p)) ∧
      CanonicalRuns (pairUp (rowList W s O)) ∧ runSet (pairUp (rowList W s O)) = (T : Set ℕ) := by
  have hm : ∀ x, x ∈ rowList W s O ↔ x ∈ bd T := by
    intro x
    have hO' : oddPart l = O.toFinset := by ext y; rw [List.mem_toFinset, hOm]
    have hnd : O.Nodup := hO.imp (fun h => ne_of_lt h)
    rw [← hrow, hO', ← oddPart_of_nodup hnd, rowSlice_oddPart hW, oddPart_of_nodup,
      List.mem_toFinset]
    exact (rowList_sorted hO).imp (fun h => ne_of_lt h)
  obtain ⟨e, c, u, -, -⟩ := decode_bd (rowList_sorted hO) hm
  exact ⟨e, c, u⟩

public theorem step8_rowSlice {α : Type*} [DecidableEq α] {lam mu : ℕ → α} {N N' : ℕ}
    {pos : α → ℕ} (g : SubGround lam mu N N' pos) (pr : α → α) {F : ℕ → Finset α}
    {W m s : ℕ} {P Tg : ℕ → List ℕ} {l : List ℕ} {X : Finset ℕ}
    (hW : 0 < W) (hP : ∀ t, ∀ e ∈ P t, e < W) (hT : ∀ t, ∀ e ∈ Tg t, e < W)
    (hperm : l.Perm ((List.range m).flatMap (fun t => packRow W t (P t)) ++
      (List.range m).flatMap (fun t => packRow W t (Tg t)))) (hs : s < m)
    (hPnd : (P s).Nodup) (hPm : ∀ x, x ∈ P s ↔ x ∈ bd (predPos mu N' pr (F s)))
    (hX : bd X = bd (predPos lam N pr (F s)) ∆ bd (exactPos lam N (F s)))
    (hTg : (Tg s).Perm (((X.filter (fun i => pos (lam i) < N')).toList.map
      (fun i => pos (lam i))).flatMap (fun e => [e, e + 1]))) :
    rowSlice W s (oddPart l) = bd (exactPos mu N' (F s)) := by
  rw [rowSlice_oddPart_two hW hP hT hperm hs, oddPart_perm hTg,
    ← conversion_exact_sub g pr (F s) X hX,
    oddPart_append, oddPart_of_nodup hPnd, oddPart_of_nodup (nodup_toList _), toList_toFinset]
  congr 1
  ext x
  rw [List.mem_toFinset, hPm]

public theorem step8_decode {α : Type*} [DecidableEq α] {lam mu : ℕ → α} {N N' : ℕ}
    {pos : α → ℕ} (g : SubGround lam mu N N' pos) (pr : α → α) {F : ℕ → Finset α}
    {W m s : ℕ} {P Tg : ℕ → List ℕ} {l O : List ℕ} {X : Finset ℕ}
    (hW : 0 < W) (hP : ∀ t, ∀ e ∈ P t, e < W) (hT : ∀ t, ∀ e ∈ Tg t, e < W)
    (hperm : l.Perm ((List.range m).flatMap (fun t => packRow W t (P t)) ++
      (List.range m).flatMap (fun t => packRow W t (Tg t)))) (hs : s < m)
    (hPnd : (P s).Nodup) (hPm : ∀ x, x ∈ P s ↔ x ∈ bd (predPos mu N' pr (F s)))
    (hX : bd X = bd (predPos lam N pr (F s)) ∆ bd (exactPos lam N (F s)))
    (hTg : (Tg s).Perm (((X.filter (fun i => pos (lam i) < N')).toList.map
      (fun i => pos (lam i))).flatMap (fun e => [e, e + 1])))
    (hO : O.Pairwise (· < ·)) (hOm : ∀ x, x ∈ O ↔ x ∈ oddPart l) :
    pairUp (rowList W s O) = (starts (exactPos mu N' (F s))).sort.map
        (fun p => (p, gapAfter (exactPos mu N' (F s)) p)) ∧
      CanonicalRuns (pairUp (rowList W s O)) ∧
      runSet (pairUp (rowList W s O)) = (exactPos mu N' (F s) : Set ℕ) ∧
      ∀ r ∈ pairUp (rowList W s O), r.2 ≤ N' := by
  obtain ⟨e, c, u⟩ := decode_row hW hO hOm
    (step8_rowSlice g pr hW hP hT hperm hs hPnd hPm hX hTg)
  exact ⟨e, c, u, canonical_stop_le c u (posSet_subset _ _ _)⟩

end M4

#print axioms pack_lt_pack_iff
#print axioms mem_rowSlice
#print axioms rowSlice_oddPart
#print axioms oddPart_perm
#print axioms rowList_rows
#print axioms rowSlice_oddPart_rows
#print axioms rowSlice_oddPart_two
#print axioms step4_rowSlice
#print axioms rowList_sorted
#print axioms decode_row
#print axioms step8_rowSlice
#print axioms step8_decode

section M6

variable {α : Type*} [DecidableEq α]

@[expose] public def RepTableOk (T : ℕ → Bool) (m q : ℕ) (rv : ℕ → α) (F : ℕ → Finset α) :
    Prop :=
  ∀ a, a < q → ∀ s, s < m → T (a * m + s) = decide (rv a ∈ F s)

@[expose] public def tableVec (T : ℕ → Bool) (m q a : ℕ) : ℕ → Bool :=
  fun s => decide (a < q ∧ s < m) && T (a * m + s)

@[expose] public def clsAt (σ : ℕ → α) (N q : ℕ) (repId : α → ℕ) (i : ℕ) : ℕ :=
  if i < N then repId (σ i) else q

@[expose] public def prevClsAt (σ : ℕ → α) (N q : ℕ) (repId : α → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then q else clsAt σ N q repId (i - 1)

public theorem repVec_eq_tableVec {T : ℕ → Bool} {m q N : ℕ} {rv : ℕ → α} {F : ℕ → Finset α}
    {σ : ℕ → α} {repId : α → ℕ} (hok : RepTableOk T m q rv F)
    (hid : ∀ i, i < N → repId (σ i) < q) (hF : ∀ s, m ≤ s → F s = ∅) (i : ℕ) :
    repVec σ N (fun x => rv (repId x)) F i = tableVec T m q (clsAt σ N q repId i) := by
  funext s
  unfold repVec tableVec clsAt
  by_cases hi : i < N
  · simp only [hi, ↓reduceIte, true_and]
    by_cases hs : s < m
    · rw [hok _ (hid i hi) s hs]; simp [hid i hi, hs]
    · rw [hF s (by omega)]; simp [hs]
  · simp [hi]

public theorem prevVec_eq_tableVec {T : ℕ → Bool} {m q N : ℕ} {rv : ℕ → α} {F : ℕ → Finset α}
    {σ : ℕ → α} {repId : α → ℕ} (hok : RepTableOk T m q rv F)
    (hid : ∀ i, i < N → repId (σ i) < q) (hF : ∀ s, m ≤ s → F s = ∅) (i : ℕ) :
    prevVec σ N (fun x => rv (repId x)) F i = tableVec T m q (prevClsAt σ N q repId i) := by
  unfold prevClsAt
  by_cases h0 : i = 0
  · subst h0; funext s; simp [prevVec, tableVec]
  · simp only [h0, ↓reduceIte]
    rw [← repVec_eq_tableVec hok hid hF]
    funext s
    simp only [prevVec, repVec]
    congr 1
    apply propext
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩

public theorem mem_predPos_iff_table {T : ℕ → Bool} {m q N : ℕ} {rv : ℕ → α}
    {F : ℕ → Finset α} {σ : ℕ → α} {repId : α → ℕ} (hok : RepTableOk T m q rv F)
    (hid : ∀ i, i < N → repId (σ i) < q) {i s : ℕ} (hi : i < N) (hs : s < m) :
    i ∈ predPos σ N (fun x => rv (repId x)) (F s) ↔ T (repId (σ i) * m + s) = true := by
  rw [hok _ (hid i hi) s hs, decide_eq_true_iff]
  simp [predPos, posSet, hi]

@[expose] public noncomputable def roundRowFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (kind : Fin n → ℕ) (r : ℤ) (f : RoundRowFamily) (c : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => roundBallBit G kind r f c v = true)

public theorem mem_roundRowFinset {n : ℕ} {G : SimpleGraph (Fin n)} {kind : Fin n → ℕ} {r : ℤ}
    {f : RoundRowFamily} {c v : Fin n} :
    v ∈ roundRowFinset G kind r f c ↔ v ∈ roundBallRow G kind r f c := by
  rw [roundRowFinset, mem_filter]
  simp only [mem_univ, true_and, roundBallBit, decide_eq_true_iff]

public theorem repTableOk_roundBall {n m q : ℕ} {G : SimpleGraph (Fin n)} {kind : Fin n → ℕ}
    {r : ℤ} {tag : ℕ → RoundRowFamily} {center : ℕ → Fin n} {rv : ℕ → Fin n} {T : ℕ → Bool}
    (hT : ∀ a, a < q → ∀ s, s < m →
      T (a * m + s) = roundBallBit G kind r (tag s) (center s) (rv a)) :
    RepTableOk T m q rv
      (fun s => if s < m then roundRowFinset G kind r (tag s) (center s) else ∅) := by
  intro a ha s hs
  rw [hT a ha s hs]
  simp only [hs, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, mem_roundRowFinset]
  simp only [roundBallBit, decide_eq_true_iff]

end M6

#print axioms repVec_eq_tableVec
#print axioms prevVec_eq_tableVec
#print axioms mem_predPos_iff_table
#print axioms mem_roundRowFinset
#print axioms repTableOk_roundBall

#print axioms count_rowList
#print axioms eq_sort_of_sorted
#print axioms mem_rowList_lt
#print axioms mem_runEndpoints
#print axioms mem_sortedRuns
#print axioms pack_div
#print axioms pack_div_mod
#print axioms pack_mod
#print axioms pairUp_cons_cons
#print axioms pairUp_nil
#print axioms rowList_append
#print axioms rowList_packRow
#print axioms runEndpoints_cons
#print axioms runEndpoints_length
#print axioms runEndpoints_nil
#print axioms runEndpoints_nodup
#print axioms stableOrder_image_keys
#print axioms stableOrder_keys_mono

end ImproveAudit
