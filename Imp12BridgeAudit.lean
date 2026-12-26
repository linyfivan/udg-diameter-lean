module

public import Imp11GlobalBudgetAudit
public import Imp03ConversionAudit
public import Boundary74LogicAudit
public import Leg74LoopAudit

namespace ImproveAudit

open Finset BaselineAudit

section Positions

variable {X : Type*}

@[expose] public def atPos (p : X → Bool) (l : List X) (k : ℕ) : Bool := (l[k]?).any p

@[expose] public def listPos (p : X → Bool) (l : List X) : Finset ℕ :=
  (range l.length).filter (fun k => atPos p l k = true)

@[expose] public def prevAt (p : X → Bool) (prev : Bool) (l : List X) (k : ℕ) : Bool :=
  if k = 0 then prev else atPos p l (k - 1)

public theorem atPos_of_lt (p : X → Bool) (l : List X) {k : ℕ} (hk : k < l.length) :
    atPos p l k = p l[k] := by
  simp [atPos, List.getElem?_eq_getElem hk]

public theorem atPos_of_le (p : X → Bool) (l : List X) {k : ℕ} (hk : l.length ≤ k) :
    atPos p l k = false := by
  simp [atPos, List.getElem?_eq_none hk]

public theorem mem_listPos {p : X → Bool} {l : List X} {k : ℕ} :
    k ∈ listPos p l ↔ atPos p l k = true := by
  unfold listPos
  rw [mem_filter, mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hk
  rw [atPos_of_le p l (by omega)] at h
  exact Bool.false_ne_true h

public theorem listPos_subset_range (p : X → Bool) (l : List X) :
    listPos p l ⊆ range l.length := filter_subset _ _

private theorem atPos_cons_succ (p : X → Bool) (a : X) (l : List X) (k : ℕ) :
    atPos p (a :: l) (k + 1) = atPos p l k := by
  simp [atPos]

private theorem atPos_cons_zero (p : X → Bool) (a : X) (l : List X) :
    atPos p (a :: l) 0 = p a := by
  simp [atPos]

private theorem prevAt_cons_succ (p : X → Bool) (prev : Bool) (a : X) (l : List X) (k : ℕ) :
    prevAt p prev (a :: l) (k + 1) = prevAt p (p a) l k := by
  cases k with
  | zero => simp [prevAt, atPos_cons_zero]
  | succ k => simp [prevAt, atPos_cons_succ]

public theorem runsFrom_eq_sum (p : X → Bool) : ∀ (prev : Bool) (l : List X),
    runsFrom p prev l = ∑ k ∈ range l.length,
      if atPos p l k = true ∧ ¬ prevAt p prev l k = true then 1 else 0
  | _, [] => by simp [runsFrom]
  | prev, a :: l => by
    rw [List.length_cons, sum_range_succ', runsFrom, runsFrom_eq_sum p (p a) l]
    simp only [atPos_cons_succ, prevAt_cons_succ, atPos_cons_zero]
    have h0 : prevAt p prev (a :: l) 0 = prev := by simp [prevAt]
    rw [h0, add_comm]
    congr 1
    cases prev <;> simp

private theorem prevAt_false_iff (p : X → Bool) (l : List X) (k : ℕ) :
    prevAt p false l k = true ↔ PrevIn (listPos p l) k := by
  unfold prevAt PrevIn
  rw [mem_listPos]
  cases k with
  | zero => simp
  | succ k => simp

public theorem card_starts_listPos (p : X → Bool) (l : List X) :
    (starts (listPos p l)).card = rowRuns p l := by
  have hsub : starts (listPos p l) ⊆ range l.length :=
    fun x hx => listPos_subset_range p l (mem_starts.mp hx).1
  have hfil : (range l.length).filter (· ∈ starts (listPos p l)) = starts (listPos p l) := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hsub]
  rw [← hfil, card_filter, rowRuns, runsFrom_eq_sum]
  refine sum_congr rfl fun k _ => ?_
  have key : k ∈ starts (listPos p l) ↔
      (atPos p l k = true ∧ ¬ prevAt p false l k = true) := by
    rw [mem_starts, mem_listPos, prevAt_false_iff]
  simp only [key]

public theorem card_bd_listPos (p : X → Bool) (l : List X) :
    (bd (listPos p l)).card = 2 * rowRuns p l := by
  rw [card_bd_eq, card_starts_listPos]

end Positions

section Canonical

private theorem mem_runSet {runs : List (ℕ × ℕ)} {x : ℕ} :
    x ∈ runSet runs ↔ ∃ r ∈ runs, r.1 ≤ x ∧ x < r.2 := Iff.rfl

private theorem canonical_lt_fst {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) :
    runs.Pairwise (fun a b => a.1 < b.1) :=
  hc.2.imp_of_mem fun ha _ h => lt_trans (hc.1 _ ha) h

private theorem canonical_run_maximal {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs)
    {r : ℕ × ℕ} (hr : r ∈ runs) :
    (0 < r.1 → r.1 - 1 ∉ runSet runs) ∧ r.2 ∉ runSet runs := by
  have pos := hc.1 r hr
  constructor
  · rintro h0 ⟨r', hr', lo, hi⟩
    by_cases e : r' = r
    · rw [e] at lo; omega
    · have := hc.1 r' hr'
      rcases rc74_separated hc.2 r' hr' r hr e with h | h <;> omega
  · rintro ⟨r', hr', lo, hi⟩
    by_cases e : r' = r
    · rw [e] at hi; omega
    · have := hc.1 r' hr'
      rcases rc74_separated hc.2 r' hr' r hr e with h | h <;> omega

public theorem canonical_length_eq_card_starts {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    runs.length = (starts S).card := by
  have hmem : ∀ x, x ∈ S ↔ x ∈ runSet runs := fun x => by rw [hs]; rfl
  have cov : Covers runs S := fun i => by rw [hmem]; rfl
  refine le_antisymm ?_ (card_starts_le_of_covers cov)
  have nd : (runs.map Prod.fst).Nodup :=
    (List.pairwise_map.mpr (canonical_lt_fst hc)).imp (fun h => ne_of_lt h)
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun s hs' => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
  refine mem_starts.mpr ⟨(hmem _).mpr ⟨r, hr, le_rfl, hc.1 r hr⟩, ?_⟩
  rintro ⟨h0, hprev⟩
  exact (canonical_run_maximal hc hr).1 h0 ((hmem _).mp hprev)

private theorem mem_canonical_iff {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs)
    (r : ℕ × ℕ) :
    r ∈ runs ↔ r.1 < r.2 ∧ (∀ x, r.1 ≤ x → x < r.2 → x ∈ runSet runs) ∧
      (0 < r.1 → r.1 - 1 ∉ runSet runs) ∧ r.2 ∉ runSet runs := by
  constructor
  · intro hr
    exact ⟨hc.1 r hr, fun x lo hi => ⟨r, hr, lo, hi⟩, canonical_run_maximal hc hr⟩
  · rintro ⟨pos, inside, noPrev, noStop⟩
    obtain ⟨r', hr', lo, hi⟩ := inside r.1 le_rfl pos
    obtain ⟨noPrev', noStop'⟩ := canonical_run_maximal hc hr'
    have pos' := hc.1 r' hr'
    have e1 : r'.1 = r.1 := by
      by_contra hne
      exact noPrev (by omega) ⟨r', hr', by omega, by omega⟩
    have e2 : r'.2 = r.2 := by
      rcases lt_trichotomy r'.2 r.2 with h | h | h
      · exact absurd (inside r'.2 (by omega) h) noStop'
      · exact h
      · exact absurd ⟨r', hr', by omega, h⟩ noStop
    have : r' = r := Prod.ext e1 e2
    rwa [this] at hr'

private theorem eq_of_pairwise_of_mem_iff {α : Type*} {R : α → α → Prop}
    (asymm : ∀ a b, R a b → ¬ R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have irr : ∀ y, ¬ R y y := fun y hy => asymm y y hy hy
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ l₂ := by
        rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | e
        · exact absurd e hne
        · exact e
      have hb : b ∈ l₁ := by
        rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e | e
        · exact absurd e.symm hne
        · exact e
      exact asymm a b (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    congr 1
    refine eq_of_pairwise_of_mem_iff asymm h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with e | e
      · subst e; exact absurd (h₁.1 _ hx) (irr _)
      · exact e
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with e | e
      · subst e; exact absurd (h₂.1 _ hx) (irr _)
      · exact e

public theorem canonical_eq_of_runSet_eq {as bs : List (ℕ × ℕ)} (ha : CanonicalRuns as)
    (hb : CanonicalRuns bs) (h : runSet as = runSet bs) : as = bs := by
  refine eq_of_pairwise_of_mem_iff (R := fun a b => a.1 < b.1)
    (fun a b h1 h2 => lt_asymm h1 h2) (canonical_lt_fst ha) (canonical_lt_fst hb) fun r => ?_
  rw [mem_canonical_iff ha, mem_canonical_iff hb, h]

@[expose] public noncomputable def canonRunList (S : Finset ℕ) : List (ℕ × ℕ) :=
  (starts S).sort.map (fun s => (s, gapAfter S s))

private theorem gapAfter_le {S : Finset ℕ} {s e : ℕ} (hs : s ≤ e) (he : e ∉ S) :
    gapAfter S s ≤ e := by
  by_contra h
  exact he (mem_of_lt_gapAfter hs (by omega))

public theorem mem_canonRunList {S : Finset ℕ} {r : ℕ × ℕ} :
    r ∈ canonRunList S ↔ r ∈ canonicalRuns S := by
  unfold canonRunList canonicalRuns
  simp only [List.mem_map, mem_sort, mem_toList]

public theorem canonRunList_canonical (S : Finset ℕ) : CanonicalRuns (canonRunList S) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · unfold canonRunList at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have sS := (mem_starts.mp ((mem_sort _).mp hs)).1
    obtain ⟨g1, g2⟩ := gapAfter_spec S s
    show s < gapAfter S s
    rcases Nat.lt_or_ge s (gapAfter S s) with h | h
    · exact h
    · have e : gapAfter S s = s := by omega
      rw [e] at g2
      exact absurd sS g2
  · unfold canonRunList
    refine List.pairwise_map.mpr ?_
    have hlt : (starts S).sort.Pairwise (fun a b => a < b) :=
      ((pairwise_sort (starts S) _).and (sort_nodup (starts S) _)).imp
        fun h => lt_of_le_of_ne h.1 h.2
    refine hlt.imp_of_mem fun {s t} _ ht hst => ?_
    obtain ⟨tS, tp⟩ := mem_starts.mp ((mem_sort _).mp ht)
    have tm : t - 1 ∉ S := fun h => tp ⟨by omega, h⟩
    show gapAfter S s < t
    have := gapAfter_le (S := S) (show s ≤ t - 1 by omega) tm
    omega

public theorem runSet_canonRunList (S : Finset ℕ) : runSet (canonRunList S) = (S : Set ℕ) := by
  ext x
  rw [mem_runSet, Finset.mem_coe, canonicalRuns_covers S x]
  simp only [mem_canonRunList]

public theorem canonRunList_length (S : Finset ℕ) : (canonRunList S).length = (starts S).card :=
  canonical_length_eq_card_starts (canonRunList_canonical S) (runSet_canonRunList S)

public theorem canonical_length_eq_rowRuns {X : Type*} {p : X → Bool} {l : List X}
    {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) (hs : runSet runs = (listPos p l : Set ℕ)) :
    runs.length = rowRuns p l := by
  rw [canonical_length_eq_card_starts hc hs, card_starts_listPos]

public theorem canonRunList_listPos_length {X : Type*} (p : X → Bool) (l : List X) :
    (canonRunList (listPos p l)).length = rowRuns p l :=
  canonical_length_eq_rowRuns (canonRunList_canonical _) (runSet_canonRunList _)

end Canonical

section Imp03

variable {α : Type*} [DecidableEq α]

public theorem exactPos_eq_listPos {σ : ℕ → α} {l : List α} (S : Finset α)
    (hσ : ∀ i (h : i < l.length), σ i = l[i]) :
    exactPos σ l.length S = listPos (fun x => decide (x ∈ S)) l := by
  ext k
  rw [mem_listPos]
  unfold exactPos posSet
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨hk, hm⟩
    rw [atPos_of_lt _ _ hk, ← hσ k hk]
    exact decide_eq_true hm
  · intro h
    have hk : k < l.length := by
      by_contra hk
      rw [atPos_of_le _ _ (by omega)] at h
      exact Bool.false_ne_true h
    rw [atPos_of_lt _ _ hk, ← hσ k hk] at h
    exact ⟨hk, of_decide_eq_true h⟩

public theorem card_starts_exactPos {σ : ℕ → α} {l : List α} (S : Finset α)
    (hσ : ∀ i (h : i < l.length), σ i = l[i]) :
    (starts (exactPos σ l.length S)).card = rowRuns (fun x => decide (x ∈ S)) l := by
  rw [exactPos_eq_listPos S hσ, card_starts_listPos]

public theorem card_bd_exactPos {σ : ℕ → α} {l : List α} (S : Finset α)
    (hσ : ∀ i (h : i < l.length), σ i = l[i]) :
    (bd (exactPos σ l.length S)).card = 2 * rowRuns (fun x => decide (x ∈ S)) l := by
  rw [exactPos_eq_listPos S hσ, card_bd_listPos]

end Imp03

section Baseline

variable {n : ℕ}

public theorem runSet_eq_listPos_restrictOrder {order : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    {X : Set (Fin n)} {runs : List (ℕ × ℕ)} (p : Fin n → Bool)
    (hp : ∀ x ∈ ground, p x = true ↔ x ∈ X) (hloc : LocalRuns order ground X runs)
    (hstop : ∀ r ∈ runs, r.2 ≤ ground.card) :
    runSet runs = (listPos p (restrictOrder order ground) : Set ℕ) := by
  have len := restrictOrder_length order ground
  ext k
  rw [Finset.mem_coe, mem_listPos]
  constructor
  · rintro ⟨r, hr, lo, hi⟩
    have hk : k < ground.card := lt_of_lt_of_le hi (hstop r hr)
    let j : Fin ground.card := ⟨k, hk⟩
    have xg := restrictAt_mem order ground j
    have xr : localRank order ground (restrictAt order ground j) = k :=
      localRank_restrictAt order ground j
    have xX : restrictAt order ground j ∈ X := by
      rw [hloc]
      refine ⟨xg, ?_⟩
      show localRank order ground (restrictAt order ground j) ∈ runSet runs
      rw [xr]; exact ⟨r, hr, lo, hi⟩
    rw [atPos_of_lt _ _ (by rw [len]; exact hk)]
    exact (hp _ xg).mpr xX
  · intro h
    have hk : k < ground.card := by
      by_contra hk
      rw [atPos_of_le _ _ (by rw [len]; omega)] at h
      exact Bool.false_ne_true h
    let j : Fin ground.card := ⟨k, hk⟩
    have xg := restrictAt_mem order ground j
    rw [atPos_of_lt _ _ (by rw [len]; exact hk)] at h
    have xX : restrictAt order ground j ∈ X := (hp _ xg).mp h
    rw [hloc] at xX
    have hm : localRank order ground (restrictAt order ground j) ∈ runSet runs := xX.2
    rwa [localRank_restrictAt order ground j] at hm

public theorem localRuns_length_eq_rowRuns {order : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    {X : Set (Fin n)} {runs : List (ℕ × ℕ)} (p : Fin n → Bool)
    (hp : ∀ x ∈ ground, p x = true ↔ x ∈ X) (hc : CanonicalRuns runs)
    (hloc : LocalRuns order ground X runs) (hstop : ∀ r ∈ runs, r.2 ≤ ground.card) :
    runs.length = rowRuns p (restrictOrder order ground) :=
  canonical_length_eq_rowRuns hc (runSet_eq_listPos_restrictOrder p hp hloc hstop)

public theorem exists_localRuns_canonical (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (p : Fin n → Bool) :
    ∃ runs, CanonicalRuns runs ∧ (∀ r ∈ runs, r.2 ≤ ground.card) ∧
      LocalRuns order ground ((ground : Set (Fin n)) ∩ {x | p x = true}) runs ∧
      runs.length = rowRuns p (restrictOrder order ground) := by
  set l := restrictOrder order ground
  have len : l.length = ground.card := restrictOrder_length order ground
  refine ⟨canonRunList (listPos p l), canonRunList_canonical _, ?_, ?_,
    canonRunList_listPos_length p l⟩
  · intro r hr
    have hr' := hr
    unfold canonRunList at hr'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr'
    have sS : s ∈ listPos p l := (mem_starts.mp ((mem_sort _).mp hs)).1
    have sl : s < l.length := mem_range.mp (listPos_subset_range p l sS)
    have ge : l.length ∉ listPos p l := fun h => by
      have := mem_range.mp (listPos_subset_range p l h); omega
    rw [← len]
    exact gapAfter_le (by omega) ge
  · unfold LocalRuns
    rw [runSet_canonRunList]
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨xg, xp⟩
      refine ⟨xg, mem_listPos.mpr ?_⟩
      have hx := restrictOrder_getElem?_localRank order ground xg
      simp only [atPos, l, hx, Option.any_some, xp]
    · rintro ⟨xg, xm⟩
      refine ⟨xg, ?_⟩
      have hx := restrictOrder_getElem?_localRank order ground xg
      have := mem_listPos.mp xm
      simpa only [atPos, l, hx, Option.any_some] using this

public theorem rowBits74_length_eq_rowRuns {K : ℕ} {row : List (ℕ × ℕ)} (hc : CanonicalRuns row)
    (hstop : ∀ r ∈ row, r.2 ≤ K) :
    row.length = rowRuns (rowBits74 K row) (List.finRange K) := by
  refine canonical_length_eq_rowRuns hc ?_
  ext k
  rw [Finset.mem_coe, mem_listPos]
  constructor
  · rintro ⟨r, hr, lo, hi⟩
    have hk : k < K := lt_of_lt_of_le hi (hstop r hr)
    rw [atPos_of_lt _ _ (by simpa using hk)]
    simp only [List.getElem_finRange, rowBits74, decide_eq_true_eq]
    exact ⟨r, hr, lo, hi⟩
  · intro h
    have hk : k < K := by
      by_contra hk
      rw [atPos_of_le _ _ (by simp; omega)] at h
      exact Bool.false_ne_true h
    rw [atPos_of_lt _ _ (by simpa using hk)] at h
    simp only [List.getElem_finRange, rowBits74, decide_eq_true_eq] at h
    exact h

public theorem localRuns_stop_bound_needed :
    LocalRuns (Equiv.refl (Fin 1)) ∅ ∅ [(0, 1)] ∧ CanonicalRuns [(0, 1)] ∧
      [(0, 1)].length = 1 ∧
      ∀ p : Fin 1 → Bool, rowRuns p (restrictOrder (Equiv.refl (Fin 1)) ∅) = 0 := by
  refine ⟨by simp [LocalRuns], ⟨by simp, by simp⟩, rfl, fun p => ?_⟩
  have h : restrictOrder (Equiv.refl (Fin 1)) ∅ = [] :=
    List.eq_nil_of_length_eq_zero (by rw [restrictOrder_length]; rfl)
  rw [h]
  rfl

end Baseline

section Sums

public theorem totalRuns_eq_sum_length {I X : Type*} (rows : Finset I) (membership : I → X → Bool)
    (l : List X) (row : I → List (ℕ × ℕ))
    (h : ∀ i ∈ rows, CanonicalRuns (row i) ∧
      runSet (row i) = (listPos (membership i) l : Set ℕ)) :
    totalRuns rows membership l = ∑ i ∈ rows, (row i).length := by
  unfold totalRuns
  exact sum_congr rfl fun i hi => (canonical_length_eq_rowRuns (h i hi).1 (h i hi).2).symm

public theorem totalRuns_restrictOrder_eq_sum_length {n : ℕ} {I : Type*} (rows : Finset I)
    (membership : I → Fin n → Bool) (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (X : I → Set (Fin n)) (row : I → List (ℕ × ℕ))
    (h : ∀ i ∈ rows, CanonicalRuns (row i) ∧ (∀ r ∈ row i, r.2 ≤ ground.card) ∧
      LocalRuns order ground (X i) (row i) ∧ ∀ x ∈ ground, membership i x = true ↔ x ∈ X i) :
    totalRuns rows membership (restrictOrder order ground) = ∑ i ∈ rows, (row i).length := by
  unfold totalRuns
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hc, hs, hl, hp⟩ := h i hi
  exact (localRuns_length_eq_rowRuns (membership i) hp hc hl hs).symm

@[expose] public noncomputable def listOrder {n : ℕ} (π : List (Fin n)) (hnd : π.Nodup)
    (hlen : π.length = n) : Fin n ≃ Fin n :=
  (Equiv.ofBijective (fun k : Fin n => π[k.val]'(by rw [hlen]; exact k.isLt)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h), rfl⟩)).symm

public theorem map_listOrder {n : ℕ} (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n) :
    (List.finRange n).map (listOrder π hnd hlen).symm = π := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp [listOrder]

public theorem restrictOrder_listOrder {n : ℕ} (π : List (Fin n)) (hnd : π.Nodup)
    (hlen : π.length = n) (ground : Finset (Fin n)) :
    restrictOrder (listOrder π hnd hlen) ground = π.filter (· ∈ ground) := by
  rw [restrictOrder_eq_filter, map_listOrder]

public theorem sum_piece_rowLengths_le {n : ℕ} {ι I : Type*} [DecidableEq I] (pieces : Finset ι)
    (rowsOf : ι → Finset I) (rows : Finset I) (membership : I → Fin n → Bool)
    (order : Fin n ≃ Fin n) (ground : ι → Finset (Fin n)) (X : ι → I → Set (Fin n))
    (row : ι → I → List (ℕ × ℕ)) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (h : ∀ P ∈ pieces, ∀ i ∈ rowsOf P, CanonicalRuns (row P i) ∧
      (∀ r ∈ row P i, r.2 ≤ (ground P).card) ∧ LocalRuns order (ground P) (X P i) (row P i) ∧
      ∀ x ∈ ground P, membership i x = true ↔ x ∈ X P i) :
    ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (row P i).length ≤
      totalRuns rows membership ((List.finRange n).map order.symm) := by
  refine le_trans (le_of_eq ?_) (sum_piece_localRuns_le pieces rowsOf rows membership
    (fun P x => decide (x ∈ ground P)) ((List.finRange n).map order.symm) hsub hdisj)
  refine sum_congr rfl fun P hP => sum_congr rfl fun i hi => ?_
  obtain ⟨hc, hs, hl, hp⟩ := h P hP i hi
  rw [localRuns_length_eq_rowRuns (membership i) hp hc hl hs, restrictOrder_eq_filter,
    rowRuns_clip_filter]

public theorem two_mul_sum_piece_rowLengths_le {n : ℕ} {ι I : Type*} [DecidableEq I]
    (pieces : Finset ι) (rowsOf : ι → Finset I) (rows : Finset I) (membership : I → Fin n → Bool)
    (order : Fin n ≃ Fin n) (ground : ι → Finset (Fin n)) (X : ι → I → Set (Fin n))
    (row : ι → I → List (ℕ × ℕ)) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (h : ∀ P ∈ pieces, ∀ i ∈ rowsOf P, CanonicalRuns (row P i) ∧
      (∀ r ∈ row P i, r.2 ≤ (ground P).card) ∧ LocalRuns order (ground P) (X P i) (row P i) ∧
      ∀ x ∈ ground P, membership i x = true ↔ x ∈ X P i) :
    2 * ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (row P i).length ≤
      2 * rows.card + orderCost rows membership ((List.finRange n).map order.symm) := by
  have h1 := sum_piece_rowLengths_le pieces rowsOf rows membership order ground X row hsub hdisj h
  have h2 := two_mul_totalRuns_le rows membership ((List.finRange n).map order.symm)
  omega

public theorem sum_piece_rowLengths_le_list {n : ℕ} {ι I : Type*} [DecidableEq I]
    (pieces : Finset ι) (rowsOf : ι → Finset I) (rows : Finset I) (membership : I → Fin n → Bool)
    (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n) (ground : ι → Finset (Fin n))
    (X : ι → I → Set (Fin n)) (row : ι → I → List (ℕ × ℕ))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows) (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (h : ∀ P ∈ pieces, ∀ i ∈ rowsOf P, CanonicalRuns (row P i) ∧
      (∀ r ∈ row P i, r.2 ≤ (ground P).card) ∧
      LocalRuns (listOrder π hnd hlen) (ground P) (X P i) (row P i) ∧
      ∀ x ∈ ground P, membership i x = true ↔ x ∈ X P i) :
    ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (row P i).length ≤ totalRuns rows membership π := by
  have := sum_piece_rowLengths_le pieces rowsOf rows membership (listOrder π hnd hlen) ground X
    row hsub hdisj h
  rwa [map_listOrder] at this

end Sums

end ImproveAudit

#print axioms ImproveAudit.atPos_of_lt
#print axioms ImproveAudit.atPos_of_le
#print axioms ImproveAudit.mem_listPos
#print axioms ImproveAudit.listPos_subset_range
#print axioms ImproveAudit.runsFrom_eq_sum
#print axioms ImproveAudit.card_starts_listPos
#print axioms ImproveAudit.card_bd_listPos
#print axioms ImproveAudit.canonical_length_eq_card_starts
#print axioms ImproveAudit.canonical_eq_of_runSet_eq
#print axioms ImproveAudit.mem_canonRunList
#print axioms ImproveAudit.canonRunList_canonical
#print axioms ImproveAudit.runSet_canonRunList
#print axioms ImproveAudit.canonRunList_length
#print axioms ImproveAudit.canonical_length_eq_rowRuns
#print axioms ImproveAudit.canonRunList_listPos_length
#print axioms ImproveAudit.exactPos_eq_listPos
#print axioms ImproveAudit.card_starts_exactPos
#print axioms ImproveAudit.card_bd_exactPos
#print axioms ImproveAudit.runSet_eq_listPos_restrictOrder
#print axioms ImproveAudit.localRuns_length_eq_rowRuns
#print axioms ImproveAudit.exists_localRuns_canonical
#print axioms ImproveAudit.rowBits74_length_eq_rowRuns
#print axioms ImproveAudit.localRuns_stop_bound_needed
#print axioms ImproveAudit.totalRuns_eq_sum_length
#print axioms ImproveAudit.totalRuns_restrictOrder_eq_sum_length
#print axioms ImproveAudit.map_listOrder
#print axioms ImproveAudit.restrictOrder_listOrder
#print axioms ImproveAudit.sum_piece_rowLengths_le
#print axioms ImproveAudit.two_mul_sum_piece_rowLengths_le
#print axioms ImproveAudit.sum_piece_rowLengths_le_list
