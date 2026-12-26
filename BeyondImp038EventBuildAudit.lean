module

public import BeyondImp038DenseCallSpecAudit
public import Order74SortAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038EventBuild

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Order BeyondImp033Lsd
  BeyondImp033Layout BeyondImp033Spec
  BeyondImp036Partition BeyondImp035Partition
  BeyondImp038DenseOp BeyondImp038SrcMachine BeyondImp038OpMachine BeyondImp038DenseTree
  BeyondImp038DenseCharge BeyondImp038DenseCallSpec BeyondImp038Arena BeyondImp038OrMachine
  BeyondImp038DescMachine

@[expose] public def endp38 (i : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x.1, i) :: (x.2, i) :: endp38 i xs

@[expose] public def rawEv38 (rows : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (List.range rows.length).flatMap fun i => endp38 i (rows.getD i [])

@[expose] public def evLe38 (e f : ℕ × ℕ) : Bool := decide (e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 ≤ f.2))

@[expose] public def evOfRuns38 (rows : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (rawEv38 rows).mergeSort evLe38

public theorem endp38_length (i : ℕ) (r : List (ℕ × ℕ)) : (endp38 i r).length = 2 * r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp only [endp38, List.length_cons, ih]; omega

public theorem endp38_snoc (i : ℕ) (l : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    endp38 i (l ++ [x]) = endp38 i l ++ [(x.1, i), (x.2, i)] := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [endp38, ih]

public theorem mem_endp38 {i : ℕ} {r : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : e ∈ endp38 i r) :
    e.2 = i ∧ ∃ x ∈ r, e.1 = x.1 ∨ e.1 = x.2 := by
  induction r with
  | nil => simp [endp38] at h
  | cons x xs ih =>
    simp only [endp38, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨rfl, x, by simp⟩
    · exact ⟨rfl, x, by simp⟩
    · obtain ⟨h1, y, hy, h2⟩ := ih h
      exact ⟨h1, y, List.mem_cons_of_mem _ hy, h2⟩

public theorem rawEv38_snoc (l : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) :
    rawEv38 (l ++ [r]) = rawEv38 l ++ endp38 l.length r := by
  unfold rawEv38
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [List.getD_append _ _ _ _ hj]
  · simp

public theorem rawEv38_length (rows : List (List (ℕ × ℕ))) :
    (rawEv38 rows).length = 2 * (rows.map List.length).sum := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih =>
    rw [rawEv38_snoc, List.length_append, ih, endp38_length]; simp; ring

public theorem mem_rawEv38 {rows : List (List (ℕ × ℕ))} {e : ℕ × ℕ} (h : e ∈ rawEv38 rows) :
    e.2 < rows.length ∧ ∃ x ∈ rows.getD e.2 [], e.1 = x.1 ∨ e.1 = x.2 := by
  unfold rawEv38 at h
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 h
  obtain ⟨e2, hx⟩ := mem_endp38 he
  rw [e2]
  exact ⟨List.mem_range.1 hi, hx⟩

public theorem endp38_pos_lt {i : ℕ} {r : List (ℕ × ℕ)} (hc : CanonicalRuns r) :
    (endp38 i r).Pairwise (fun e f => e.1 < f.1) := by
  induction r with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨pos, sep⟩ := hc
    have hx := pos x (by simp)
    have hsep := List.pairwise_cons.1 sep
    have big : ∀ e ∈ endp38 i xs, x.2 < e.1 := by
      intro e he
      obtain ⟨-, y, hy, h⟩ := mem_endp38 he
      have := hsep.1 y hy
      have := pos y (List.mem_cons_of_mem _ hy)
      omega
    simp only [endp38]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (ih ⟨fun y hy => pos y
      (List.mem_cons_of_mem _ hy), hsep.2⟩))
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hx
      · have := big e he; omega
    · exact big

public theorem rawEv38_rowMajor {rows : List (List (ℕ × ℕ))} (hc : ∀ r ∈ rows, CanonicalRuns r) :
    (rawEv38 rows).Pairwise (fun e f => e.1 = f.1 → e.2 < f.2) := by
  induction rows using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton l r ih =>
    rw [rawEv38_snoc, List.pairwise_append]
    refine ⟨ih fun r' hr' => hc r' (by simp [hr']), ?_, ?_⟩
    · exact (endp38_pos_lt (hc r (by simp))).imp fun h e => by omega
    · intro e he f hf _
      rw [(mem_endp38 hf).1]
      exact (mem_rawEv38 he).1

public theorem rawEv38_nodup {rows : List (List (ℕ × ℕ))} (hc : ∀ r ∈ rows, CanonicalRuns r) :
    (rawEv38 rows).Nodup :=
  (rawEv38_rowMajor hc).imp fun h e => by rw [e] at h; exact absurd (h rfl) (lt_irrefl _)

public theorem evOfRuns38_perm (rows : List (List (ℕ × ℕ))) :
    (evOfRuns38 rows).Perm (rawEv38 rows) :=
  List.mergeSort_perm _ _

public theorem evOfRuns38_length (rows : List (List (ℕ × ℕ))) :
    (evOfRuns38 rows).length = 2 * (rows.map List.length).sum := by
  rw [(evOfRuns38_perm rows).length_eq, rawEv38_length]

public theorem evOfRuns38_sorted {rows : List (List (ℕ × ℕ))} (hc : ∀ r ∈ rows, CanonicalRuns r) :
    (evOfRuns38 rows).Pairwise EvLt := by
  have h1 : (evOfRuns38 rows).Pairwise fun a b => evLe38 a b = true :=
    List.pairwise_mergeSort (le := evLe38)
      (fun a b c hab hbc => by
        simp only [evLe38, decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        by_cases h : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
        · simp [evLe38, h]
        · have : b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2) := by omega
          simp [evLe38, this]) _
  have h2 : (evOfRuns38 rows).Nodup := (evOfRuns38_perm rows).nodup_iff.2 (rawEv38_nodup hc)
  refine (h1.and h2).imp fun ⟨hab, hne⟩ => ?_
  simp only [evLe38, decide_eq_true_eq] at hab
  unfold EvLt
  rcases hab with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, lt_of_le_of_ne h' fun e => hne ?_⟩
    exact Prod.ext h e

public theorem mem_evOfRuns38 {rows : List (List (ℕ × ℕ))} {e : ℕ × ℕ}
    (h : e ∈ evOfRuns38 rows) :
    e.2 < rows.length ∧ ∃ x ∈ rows.getD e.2 [], e.1 = x.1 ∨ e.1 = x.2 :=
  mem_rawEv38 ((evOfRuns38_perm rows).mem_iff.1 h)

theorem countP_endp38_row (i i' : ℕ) (s : ℕ) (r : List (ℕ × ℕ)) :
    (endp38 i' r).countP (fun e => decide (e.1 < s ∧ e.2 = i)) =
      if i' = i then (endp38 i r).countP (fun e => decide (e.1 < s)) else 0 := by
  induction r with
  | nil => simp [endp38]
  | cons x xs ih =>
    by_cases h : i' = i
    · subst h; simp only [endp38, List.countP_cons, ih]; simp
    · simp only [endp38, List.countP_cons, ih, h]; simp

public theorem countP_rawEv38 (rows : List (List (ℕ × ℕ))) (s i : ℕ) :
    (rawEv38 rows).countP (fun e => decide (e.1 < s ∧ e.2 = i)) =
      (endp38 i (rows.getD i [])).countP (fun e => decide (e.1 < s)) := by
  induction rows using List.reverseRecOn with
  | nil => simp [rawEv38, endp38]
  | append_singleton l r ih =>
    rw [rawEv38_snoc, List.countP_append, ih, countP_endp38_row]
    rcases lt_trichotomy i l.length with hi | hi | hi
    · have ne : l.length ≠ i := by omega
      rw [List.getD_append _ _ _ _ hi]; simp [ne]
    · subst hi
      have : (endp38 l.length (l.getD l.length [])) = [] := by
        rw [List.getD_eq_default _ _ le_rfl]; rfl
      rw [this]; simp
    · have ne : l.length ≠ i := by omega
      rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simp; omega)]; simp [endp38, ne]

public theorem endp38_parity {i : ℕ} {r : List (ℕ × ℕ)} (hc : CanonicalRuns r) (s : ℕ) :
    ((endp38 i r).countP (fun e => decide (e.1 < s + 1)) % 2 == 1) = true ↔ s ∈ runSet r := by
  induction r with
  | nil => simp [endp38, runSet]
  | cons x xs ih =>
    obtain ⟨pos, sep⟩ := hc
    have hx := pos x (by simp)
    have hsep := List.pairwise_cons.1 sep
    have ih' := ih ⟨fun y hy => pos y (List.mem_cons_of_mem _ hy), hsep.2⟩
    have big : ∀ y ∈ xs, x.2 < y.1 ∧ y.1 < y.2 := fun y hy =>
      ⟨hsep.1 y hy, pos y (List.mem_cons_of_mem _ hy)⟩
    have mem : s ∈ runSet (x :: xs) ↔ (x.1 ≤ s ∧ s < x.2) ∨ s ∈ runSet xs := by
      simp [runSet]
    rw [mem]
    simp only [endp38, List.countP_cons]
    by_cases h2 : x.2 ≤ s
    · have : ¬ (x.1 ≤ s ∧ s < x.2) := by omega
      simp only [this, false_or, ← ih']
      simp only [show x.1 < s + 1 from by omega, show x.2 < s + 1 from by omega, decide_true,
        ↓reduceIte]
      rw [show (List.countP (fun e => decide (e.1 < s + 1)) (endp38 i xs) + 1 + 1) % 2 =
        List.countP (fun e => decide (e.1 < s + 1)) (endp38 i xs) % 2 by omega]
    · have z : (endp38 i xs).countP (fun e => decide (e.1 < s + 1)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he
        obtain ⟨-, y, hy, h⟩ := mem_endp38 he
        have := big y hy
        simp only [decide_eq_true_eq]; omega
      have nx : s ∉ runSet xs := by
        rintro ⟨y, hy, h⟩
        have := big y hy; omega
      simp only [z, nx, or_false, show ¬ x.2 < s + 1 from by omega, decide_false]
      by_cases h1 : x.1 ≤ s
      · simp [show x.1 < s + 1 from by omega, h1, show s < x.2 from by omega]
      · simp [show ¬ x.1 < s + 1 from by omega, h1]

public theorem pre_evOfRuns38 {rows : List (List (ℕ × ℕ))} (hc : ∀ r ∈ rows, CanonicalRuns r)
    (s i : ℕ) : pre (evOfRuns38 rows) (s + 1) i = true ↔ s ∈ runSet (rows.getD i []) := by
  have hci : CanonicalRuns (rows.getD i []) := by
    rcases Nat.lt_or_ge i rows.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hc _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; exact ⟨by simp, List.Pairwise.nil⟩
  unfold pre
  rw [(evOfRuns38_perm rows).countP_eq, countP_rawEv38]
  exact endp38_parity hci s

public theorem pre_evOfRuns38_local {n : ℕ} {ord : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    {rows : List (List (ℕ × ℕ))} {X : ℕ → Set (Fin n)} (hc : ∀ r ∈ rows, CanonicalRuns r)
    (hX : ∀ i < rows.length, LocalRuns ord ground (X i) (rows.getD i [])) {x : Fin n}
    (hx : x ∈ ground) {i : ℕ} (hi : i < rows.length) :
    pre (evOfRuns38 rows) (localRank ord ground x + 1) i = true ↔ x ∈ X i := by
  rw [pre_evOfRuns38 hc, hX i hi]
  simp [hx]

section Call
variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)

@[expose] public def grpSrc38 (p : Fin L.count) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    List (List (ℕ × ℕ)) :=
  (groupRows L p g).map row

public theorem grpSrc38_length (p : Fin L.count) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    (grpSrc38 L p g row).length = (groupSites L p g).card := by
  simp [grpSrc38, groupRows]

theorem grpSrc38_getD {p : Fin L.count} {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)} {i : ℕ}
    (hi : i < (groupRows L p g).length) :
    (grpSrc38 L p g row).getD i [] = row ((groupRows L p g)[i]) := by
  rw [List.getD_eq_getElem _ _ (by simpa [grpSrc38] using hi)]; simp [grpSrc38]

theorem groupRows_mem_src {p : Fin L.count} {g : Fin L.G} {v : Fin n}
    (hv : v ∈ groupRows L p g) : v ∈ L.piece p \ L.bd := by
  have := (mem_groupSites.1 ((groupRows_ok L p g).2 v hv))
  rw [Finset.mem_sdiff]
  exact ⟨by simp [StaticData74.piece, this.1], this.2.1⟩

public theorem grpSrc38_sum (p : Fin L.count) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    ((grpSrc38 L p g row).map List.length).sum = ∑ v ∈ groupSites L p g, (row v).length := by
  unfold grpSrc38
  rw [List.map_map, ← List.sum_toFinset _ (groupRows_ok L p g).1]
  unfold groupRows
  rw [Finset.sort_toFinset]
  rfl

variable {L}

theorem grpSrc38_facts {p : Fin L.count} {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {ord : Fin n ≃ Fin n} {gr : Finset (Fin n)} {X : Fin n → Set (Fin n)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) :
    (∀ r ∈ grpSrc38 L p g row, CanonicalRuns r) ∧
    (∀ r ∈ grpSrc38 L p g row, ∀ x ∈ r, x.1 < x.2 ∧ x.2 ≤ gr.card) := by
  refine ⟨fun r hr => ?_, fun r hr x hx => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    exact (h v (groupRows_mem_src L hv)).1
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have := h v (groupRows_mem_src L hv)
    exact ⟨this.1.1 x hx, this.2.1 x hx⟩

theorem grpSrc38_bounds (hn : 32 ≤ n) {p : Fin L.count} {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {ord : Fin n ≃ Fin n} {gr : Finset (Fin n)} {X : Fin n → Set (Fin n)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) :
    ∀ e ∈ evOfRuns38 (grpSrc38 L p g row),
      e.2 < 2 ^ nsH38 n ∧ e.1 < 2 ^ wordWidth 96 n ∧ e.1 ≤ gr.card := by
  intro e he
  obtain ⟨e2, x, hx, e1⟩ := mem_evOfRuns38 he
  have hl := grpSrc38_length L p g row
  have hS : (groupSites L p g).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hG : gr.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hp : n + 2 ≤ 2 ^ nsH38 n := Nat.le_pow_clog (by norm_num) _
  have hw : 2 ^ nsH38 n ≤ 2 ^ wordWidth 96 n :=
    Nat.pow_le_pow_right (by norm_num) (by
      rw [(zz38_facts hn).2.2.2.2.1]; unfold nsH38; omega)
  have hxr : x.1 < x.2 ∧ x.2 ≤ gr.card := by
    have hm : (grpSrc38 L p g row).getD e.2 [] ∈ grpSrc38 L p g row := by
      rw [List.getD_eq_getElem _ _ e2]; exact List.getElem_mem _
    exact (grpSrc38_facts h).2 _ hm x hx
  refine ⟨by omega, by omega, by omega⟩

public theorem evA38_spec (hn : 32 ≤ n) {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)} (g : Fin L.G)
    (src : DenseSources38 ctx L u j t p crow rowB) :
    (evOfRuns38 (grpSrc38 L p g crow)).Pairwise EvLt ∧
    (∀ e ∈ evOfRuns38 (grpSrc38 L p g crow),
      e.2 < 2 ^ nsH38 n ∧ e.1 < 2 ^ wordWidth 96 n ∧ e.1 ≤ (pieceGround74 ctx L p).card) ∧
    (∀ x ∈ pieceGround74 ctx L p, ∀ i (hi : i < (groupRows L p g).length),
      pre (evOfRuns38 (grpSrc38 L p g crow))
          (localRank (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p) x + 1) i = true ↔
        x ∈ clipRow74 ctx L j p (.cumulative (t : ℕ)) ((groupRows L p g)[i])) ∧
    (evOfRuns38 (grpSrc38 L p g crow)).length = 2 * denseLA38 ctx L u j t p g := by
  have F := grpSrc38_facts (g := g) src.1
  refine ⟨evOfRuns38_sorted F.1, grpSrc38_bounds hn src.1, fun x hx i hi => ?_, ?_⟩
  · refine pre_evOfRuns38_local (X := fun i => if h : i < (groupRows L p g).length then
      clipRow74 ctx L j p (.cumulative (t : ℕ)) ((groupRows L p g)[i]) else ∅) F.1 (fun i' hi' => ?_) hx
      (by simpa [grpSrc38] using hi) |>.trans ?_
    · have hi'' : i' < (groupRows L p g).length := by simpa [grpSrc38] using hi'
      rw [grpSrc38_getD L hi'']; simp only [hi'', ↓reduceDIte]
      exact (src.1 _ (groupRows_mem_src L (List.getElem_mem hi''))).2.2
    · simp only [hi, ↓reduceDIte]
  · rw [evOfRuns38_length, grpSrc38_sum, ← denseLA38_eq_length ctx L u j t p g crow
      fun v hv => src.1 v (by
        have := mem_groupSites.1 hv
        rw [Finset.mem_sdiff]; exact ⟨by simp [StaticData74.piece, this.1], this.2.1⟩)]

public theorem evB38_spec (hn : 32 ≤ n) {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)} (g : Fin L.G)
    (src : DenseSources38 ctx L u j t p crow rowB) :
    (evOfRuns38 (grpSrc38 L p g rowB)).Pairwise EvLt ∧
    (∀ e ∈ evOfRuns38 (grpSrc38 L p g rowB),
      e.2 < 2 ^ nsH38 n ∧ e.1 < 2 ^ wordWidth 96 n ∧ e.1 ≤ (pieceGround74 ctx L p).card) ∧
    (∀ x ∈ pieceGround74 ctx L p, ∀ i (hi : i < (groupRows L p g).length),
      pre (evOfRuns38 (grpSrc38 L p g rowB))
          (localRank (ordS33 ctx u j t) (pieceGround74 ctx L p) x + 1) i = true ↔
        x ∈ clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) ((groupRows L p g)[i])) ∧
    (evOfRuns38 (grpSrc38 L p g rowB)).length = 2 * denseLB38 ctx L u j t p g := by
  have F := grpSrc38_facts (g := g) src.2
  refine ⟨evOfRuns38_sorted F.1, grpSrc38_bounds hn src.2, fun x hx i hi => ?_, ?_⟩
  · refine pre_evOfRuns38_local (X := fun i => if h : i < (groupRows L p g).length then
      clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) ((groupRows L p g)[i]) else ∅) F.1 (fun i' hi' => ?_) hx
      (by simpa [grpSrc38] using hi) |>.trans ?_
    · have hi'' : i' < (groupRows L p g).length := by simpa [grpSrc38] using hi'
      rw [grpSrc38_getD L hi'']; simp only [hi'', ↓reduceDIte]
      exact (src.2 _ (groupRows_mem_src L (List.getElem_mem hi''))).2.2
    · simp only [hi, ↓reduceDIte]
  · rw [evOfRuns38_length, grpSrc38_sum, ← denseLB38_eq_length ctx L u j t p g rowB
      fun v hv => src.2 v (by
        have := mem_groupSites.1 hv
        rw [Finset.mem_sdiff]; exact ⟨by simp [StaticData74.piece, this.1], this.2.1⟩)]

public theorem evKeys38_fit {p : Fin L.count} {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {ord : Fin n ≃ Fin n} {gr : Finset (Fin n)} {X : Fin n → Set (Fin n)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) :
    (gr.card + 1) * (evOfRuns38 (grpSrc38 L p g row)).length ≤ 2 ^ (3 * nsH38 n) := by
  have F := grpSrc38_facts (g := g) h
  set c := gr.card
  have each : ∀ x ∈ (grpSrc38 L p g row).map List.length, x ≤ (c + 1) / 2 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact canonicalRuns_length_le (F.1 r hr) fun y hy => (F.2 r hr y hy).2
  have sum := List.sum_le_length_nsmul _ _ each
  rw [List.length_map, grpSrc38_length, smul_eq_mul] at sum
  have hS : (groupSites L p g).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hG : c ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hp : n + 2 ≤ 2 ^ nsH38 n := Nat.le_pow_clog (by norm_num) _
  rw [evOfRuns38_length]
  have k1 : 2 * ((grpSrc38 L p g row).map List.length).sum ≤ n * (n + 1) := by
    have : 2 * ((c + 1) / 2) ≤ n + 1 := by omega
    calc _ ≤ 2 * ((groupSites L p g).card * ((c + 1) / 2)) := by omega
      _ = (groupSites L p g).card * (2 * ((c + 1) / 2)) := by ring
      _ ≤ n * (n + 1) := Nat.mul_le_mul hS this
  calc (c + 1) * (2 * ((grpSrc38 L p g row).map List.length).sum)
      ≤ (n + 2) * ((n + 2) * (n + 2)) := Nat.mul_le_mul (by omega)
        (k1.trans (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ 2 ^ nsH38 n * (2 ^ nsH38 n * 2 ^ nsH38 n) :=
        Nat.mul_le_mul hp (Nat.mul_le_mul hp hp)
    _ = 2 ^ (3 * nsH38 n) := by rw [← pow_add, ← pow_add]; ring_nf

end Call

theorem map_getD_range38 (l : List (ℕ × ℕ)) :
    (List.range l.length).map (fun i => l.getD i (0, 0)) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h2
  simp [List.getElem?_eq_getElem (by simpa using h2)]

public theorem stable_eq_evOfRuns38 {rows : List (List (ℕ × ℕ))}
    (hc : ∀ r ∈ rows, CanonicalRuns r) {ord : List ℕ}
    (hs : IsStableOrder (fun i => ((rawEv38 rows).getD i (0, 0)).1) (rawEv38 rows).length ord) :
    ord.map (fun i => (rawEv38 rows).getD i (0, 0)) = evOfRuns38 rows := by
  set ev := rawEv38 rows with hev
  have perm : (ord.map fun i => ev.getD i (0, 0)).Perm ev := by
    have := hs.1.map (fun i => ev.getD i (0, 0))
    rwa [map_getD_range38] at this
  have rm := List.pairwise_iff_getElem.1 (rawEv38_rowMajor hc)
  have sorted : (ord.map fun i => ev.getD i (0, 0)).Pairwise EvLt := by
    rw [List.pairwise_map]
    refine hs.2.imp_of_mem fun {a b} ha hb h => ?_
    have ha' : a < ev.length := List.mem_range.1 (hs.1.mem_iff.1 ha)
    have hb' : b < ev.length := List.mem_range.1 (hs.1.mem_iff.1 hb)
    unfold StableBefore at h
    unfold EvLt
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · beta_reduce at h1 ⊢
      refine Or.inr ⟨h1, ?_⟩
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at h1 ⊢
      exact rm a b ha' hb' h2 h1
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by unfold EvLt at hab hba; omega)
    sorted (evOfRuns38_sorted hc) (perm.trans (evOfRuns38_perm rows).symm)

public theorem evOfRuns38_eq_of {rows : List (List (ℕ × ℕ))} {l : List (ℕ × ℕ)}
    (hc : ∀ r ∈ rows, CanonicalRuns r) (hp : l.Perm (rawEv38 rows)) (hs : l.Pairwise EvLt) :
    evOfRuns38 rows = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by unfold EvLt at hab hba; omega)
    (evOfRuns38_sorted hc) hs ((evOfRuns38_perm rows).trans hp.symm)

public theorem keysFit38 {k N R : ℕ} {pos : ℕ → ℕ} (hpos : ∀ i < k, pos i ≤ N)
    (hR : (N + 1) * k ≤ 2 ^ R) : ∀ i, i < k → (pos i * 0 + pos i) * k + i < 2 ^ R := by
  intro i hi
  have h1 := hpos i hi
  have : pos i * k + k ≤ (N + 1) * k := by
    have := Nat.mul_le_mul_right k h1; rw [Nat.add_mul, one_mul]; omega
  rw [Nat.mul_zero, Nat.zero_add]
  omega

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

local macro "oframe " "[" W:ident "] " o:term : tactic => `(tactic| (
  (repeat' refine Only.upd ?_ ?_ ?_) <;> first | exact $o | omega | (unfold $W; omega)))

theorem rpw_get38 {w : ℕ} {m : Mem w} : ∀ {S : ℕ} {rs : List (ℕ × ℕ)}, RunPairWords m S rs →
    ∀ c (hc : c < rs.length), Holds m (S + 3 * c) rs[c].1 ∧ Holds m (S + 3 * c + 1) rs[c].2
  | _, [], _, c, hc => absurd hc (by simp)
  | S, (lo, hi) :: tl, h, c, hc => by
    obtain ⟨-, -, h0, h1, h2⟩ := h
    rcases c with _ | c
    · exact ⟨h0, h1⟩
    · have := rpw_get38 h2 c (by simpa using hc)
      simp only [List.getElem_cons_succ]
      rw [show S + 3 * (c + 1) = S + 3 + 3 * c by ring]
      exact this

theorem endp38_getD {i : ℕ} : ∀ {rs : List (ℕ × ℕ)} {c : ℕ} (hc : c < rs.length),
    (endp38 i rs).getD (2 * c) (0, 0) = (rs[c].1, i) ∧
      (endp38 i rs).getD (2 * c + 1) (0, 0) = (rs[c].2, i)
  | [], _, hc => absurd hc (by simp)
  | x :: xs, c, hc => by
    rcases c with _ | c
    · simp [endp38]
    · have := endp38_getD (i := i) (rs := xs) (c := c) (by simpa using hc)
      simp only [endp38, List.getElem_cons_succ]
      rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, show 2 * c + 1 + 1 + 1 = 2 * c + 1 + 1 + 1 from rfl]
      simpa [List.getD_cons_succ] using this

@[expose] public def genInnerBody38 (X : ℕ) : Stmt :=
  .seq (derefWordCell (X + 8) 0 (X + 9))
  (.seq (storeWordDeref (X + 9) (X + 5) 0)
  (.seq (storeWordDeref (X + 3) (X + 6) 0)
  (.seq (derefWordCell (X + 8) 1 (X + 9))
  (.seq (storeWordDeref (X + 9) (X + 5) 1)
  (.seq (storeWordDeref (X + 3) (X + 6) 1)
  (.seq (addConstCell (X + 5) (X + 5) 2)
  (.seq (addConstCell (X + 6) (X + 6) 2)
  (.seq (addConstCell (X + 4) (X + 4) 2)
  (.seq (addConstCell (X + 8) (X + 8) 3) (subConstCell (X + 7) (X + 7) 1))))))))))

@[expose] public def genInner38 (X : ℕ) : Stmt := whileCell (X + 7) (genInnerBody38 X)

@[expose] public def InnerWr38 (P Q X t0 c x : ℕ) : Prop :=
  (P + t0 ≤ x ∧ x < P + t0 + 2 * c) ∨ (Q + t0 ≤ x ∧ x < Q + t0 + 2 * c) ∨ (X + 4 ≤ x ∧ x < X + 10)

section Gen
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem genInner38_spec {X P Q T S t0 i : ℕ} {rs : List (ℕ × ℕ)} {m : Mem w}
    (hPQ : P + T ≤ Q) (hQX : Q + T ≤ X) (hX : X + 14 < 2 ^ w) (hT : t0 + 2 * rs.length ≤ T)
    (hS : S + 3 * rs.length ≤ P) (src : RunPairWords m S rs)
    (h4 : Holds m (X + 4) t0) (h5 : Holds m (X + 5) (P + t0)) (h6 : Holds m (X + 6) (Q + t0))
    (h7 : Holds m (X + 7) rs.length) (h8 : Holds m (X + 8) S) (h3 : Holds m (X + 3) i) :
    MemSpec (genInner38 X) m fun k m' =>
      (∀ q < 2 * rs.length, Holds m' (P + t0 + q) ((endp38 i rs).getD q (0, 0)).1 ∧
        Holds m' (Q + t0 + q) ((endp38 i rs).getD q (0, 0)).2) ∧
      Holds m' (X + 4) (t0 + 2 * rs.length) ∧ Holds m' (X + 5) (P + (t0 + 2 * rs.length)) ∧
      Holds m' (X + 6) (Q + (t0 + 2 * rs.length)) ∧
      Only (InnerWr38 P Q X t0 rs.length) m m' ∧ k ≤ 77 * rs.length + 3 := by
  set c := rs.length with hc
  have rd := rpw_get38 src
  unfold genInner38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun d m1 => d ≤ c ∧ Holds m1 (X + 7) (c - d) ∧ Holds m1 (X + 8) (S + 3 * d) ∧
      Holds m1 (X + 4) (t0 + 2 * d) ∧ Holds m1 (X + 5) (P + t0 + 2 * d) ∧
      Holds m1 (X + 6) (Q + t0 + 2 * d) ∧
      (∀ q < 2 * d, Holds m1 (P + t0 + q) ((endp38 i rs).getD q (0, 0)).1 ∧
        Holds m1 (Q + t0 + q) ((endp38 i rs).getD q (0, 0)).2) ∧
      Only (InnerWr38 P Q X t0 c) m m1)
    (fun d => c - d) (fun d => 77 * (c - d)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using h7, by simpa using h8, by simpa using h4, by simpa using h5,
      by simpa using h6, fun q hq => by omega, Only.refl _ _⟩) ?_
  · rintro d m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro d m1 u ⟨hd, a7, a8, a4, a5, a6, aw, o⟩ hu hz
    have hlt : d < c := by
      by_contra hc'
      rw [show c - d = 0 by omega] at a7
      rw [a7] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨r0, r1⟩ := rd d hlt
    have b0 : Holds m1 (S + 3 * d) rs[d].1 :=
      (o _ (by omega) (by unfold InnerWr38; omega)).trans r0
    have b1 : Holds m1 (S + 3 * d + 1) rs[d].2 :=
      (o _ (by omega) (by unfold InnerWr38; omega)).trans r1
    have a3 : Holds m1 (X + 3) i := (o _ (by omega) (by unfold InnerWr38; omega)).trans h3
    obtain ⟨e0, e1⟩ := endp38_getD (i := i) hlt
    unfold genInnerBody38
    mstep derefWordCell_spec (p := S + 3 * d) (off := 0) a8 b0
    mstep storeWordDeref_spec (p := P + t0 + 2 * d) (off := 0) (by hread) (by hread)
    mstep storeWordDeref_spec (p := Q + t0 + 2 * d) (off := 0) (by hread) (by hread)
    mstep derefWordCell_spec (p := S + 3 * d) (off := 1) (by hread) (by hread)
    mstep storeWordDeref_spec (p := P + t0 + 2 * d) (off := 1) (by hread) (by hread)
    mstep storeWordDeref_spec (p := Q + t0 + 2 * d) (off := 1) (by hread) (by hread)
    mstep addConstCell_spec (a := P + t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := Q + t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := S + 3 * d) (k := 3) (by hread)
    mlast subConstCell_spec (a := c - d) (k := 1) (by hread)
    refine ⟨d + 1, ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_⟩, by omega, by omega⟩
    · rw [show c - (d + 1) = c - d - 1 by omega]; hread
    · rw [show S + 3 * (d + 1) = S + 3 * d + 3 by ring]; hread
    · rw [show t0 + 2 * (d + 1) = t0 + 2 * d + 2 by ring]; hread
    · rw [show P + t0 + 2 * (d + 1) = P + t0 + 2 * d + 2 by ring]; hread
    · rw [show Q + t0 + 2 * (d + 1) = Q + t0 + 2 * d + 2 by ring]; hread
    · rcases Nat.lt_or_ge q (2 * d) with h | h
      · obtain ⟨w0, w1⟩ := aw q h
        exact ⟨by hread, by hread⟩
      · rcases (show q = 2 * d ∨ q = 2 * d + 1 by omega) with rfl | rfl
        · rw [e0]; exact ⟨by hread, by hread⟩
        · rw [e1]; exact ⟨by hread, by hread⟩
    · oframe [InnerWr38] o
  · rintro k m' ⟨d, ⟨hd, a7, -, a4, a5, a6, aw, o⟩, hz, hk⟩
    have ed : d = c := by
      by_contra hc'
      rw [a7] at hz
      exact ofNat_word_ne_zero (by omega : 0 < c - d) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ed
    refine ⟨aw, a4, by rw [← Nat.add_assoc]; exact a5, by rw [← Nat.add_assoc]; exact a6, o, ?_⟩
    simp only [Nat.sub_zero] at hk
    omega

end Gen

@[expose] public def selPre38 (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    List (List (ℕ × ℕ)) :=
  ((List.range j).filter (fun j' => sel j' == 1)).map (rows.getD · [])

@[expose] public def selRuns38 (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) : ℕ :=
  ((selPre38 sel rows j).map List.length).sum

theorem selPre38_succ (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    selPre38 sel rows (j + 1) =
      selPre38 sel rows j ++ (if sel j = 1 then [rows.getD j []] else []) := by
  unfold selPre38
  rw [List.range_succ, List.filter_append]
  by_cases h : sel j = 1 <;> simp [h]

theorem selRuns38_succ (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    selRuns38 sel rows (j + 1) =
      selRuns38 sel rows j + (if sel j = 1 then (rows.getD j []).length else 0) := by
  unfold selRuns38
  rw [selPre38_succ]
  by_cases h : sel j = 1 <;> simp [h]

theorem selRuns38_mono (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) {j j' : ℕ} (h : j ≤ j') :
    selRuns38 sel rows j ≤ selRuns38 sel rows j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h' | h'
    · rw [selRuns38_succ]; have := ih (by omega); omega
    · rw [show j = j' + 1 by omega]

theorem rawEv38_selPre_succ (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    rawEv38 (selPre38 sel rows (j + 1)) = rawEv38 (selPre38 sel rows j) ++
      endp38 (selPre38 sel rows j).length (if sel j = 1 then rows.getD j [] else []) := by
  rw [selPre38_succ]
  by_cases h : sel j = 1
  · simp only [h, ite_true, rawEv38_snoc]
  · simp [h, endp38]

theorem rpw_frame38 {w : ℕ} {m m' : Mem w} : ∀ {S : ℕ} {rs : List (ℕ × ℕ)}, RunPairWords m S rs →
    (∀ a, S ≤ a → a < S + 3 * rs.length → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) →
    RunPairWords m' S rs
  | _, [], _, _ => trivial
  | S, (lo, hi) :: tl, h, e => by
    obtain ⟨f0, f1, h0, h1, h2⟩ := h
    refine ⟨f0, f1, (e S (by omega) (by simp only [List.length_cons]; omega)).trans h0,
      (e (S + 1) (by omega) (by simp only [List.length_cons]; omega)).trans h1, rpw_frame38 h2 fun a ha hb => e a
        (by omega) (by simp at hb ⊢; omega)⟩

@[expose] public def genOuterBody38 (X : ℕ) : Stmt :=
  .seq (derefWordCell (X + 1) 1 (X + 9))
  (.seq (derefWordCell (X + 1) 0 (X + 10))
  (.seq (subCells (X + 7) (X + 9) (X + 10))
  (.seq (derefWordCell (X + 2) 0 (X + 11))
  (.seq (mulCells (X + 7) (X + 7) (X + 11))
  (.seq (mulCells (X + 10) (X + 10) (X + 12))
  (.seq (order74OpCells .add (X + 8) (X + 10) (X + 13))
  (.seq (genInner38 X)
  (.seq (order74OpCells .add (X + 3) (X + 3) (X + 11))
  (.seq (addConstCell (X + 1) (X + 1) 1)
  (.seq (addConstCell (X + 2) (X + 2) 1) (subConstCell X X 1)))))))))))

@[expose] public def genEv38M (X b F k P Q : ℕ) : Stmt :=
  .seq (storeConstCell k X)
  (.seq (storeConstCell b (X + 1))
  (.seq (storeConstCell F (X + 2))
  (.seq (storeConstCell 0 (X + 3))
  (.seq (storeConstCell 0 (X + 4))
  (.seq (storeConstCell P (X + 5))
  (.seq (storeConstCell Q (X + 6))
  (.seq (storeConstCell 3 (X + 12))
  (.seq (storeConstCell (b + k + 1) (X + 13)) (whileCell X (genOuterBody38 X))))))))))

public theorem genEv38M_realFree (X b F k P Q : ℕ) : (genEv38M X b F k P Q).RealFree = true := rfl

@[expose] public def GenWr38 (P Q X Tc x : ℕ) : Prop :=
  (P ≤ x ∧ x < P + Tc) ∨ (Q ≤ x ∧ x < Q + Tc) ∨ (X ≤ x ∧ x < X + 14)

section Gen2
variable {w : ℕ}

set_option maxHeartbeats 16000000 in

public theorem genEv38M_spec {X b F P Q Tc : ℕ} {rows : List (List (ℕ × ℕ))} {sel : ℕ → ℕ}
    {m : Mem w} (hRL : b + rows.length + 1 + 3 * runsBefore rows rows.length ≤ P)
    (hF : F + rows.length ≤ P) (hPQ : P + Tc ≤ Q) (hQX : Q + Tc ≤ X) (hX : X + 14 < 2 ^ w)
    (hT : 2 * selRuns38 sel rows rows.length ≤ Tc) (rl : RowList74 m b rows)
    (hs : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m (F + j) (sel j)) :
    MemSpec (genEv38M X b F rows.length P Q) m fun k m' =>
      (∀ q < 2 * selRuns38 sel rows rows.length,
        Holds m' (P + q) ((rawEv38 (selPre38 sel rows rows.length)).getD q (0, 0)).1 ∧
        Holds m' (Q + q) ((rawEv38 (selPre38 sel rows rows.length)).getD q (0, 0)).2) ∧
      Holds m' (X + 4) (2 * selRuns38 sel rows rows.length) ∧
      Only (GenWr38 P Q X Tc) m m' ∧
      k ≤ 81 * rows.length + 77 * selRuns38 sel rows rows.length + 30 := by
  set K := rows.length with hK
  set RT := selRuns38 sel rows K with hRT
  have rbK : ∀ j ≤ K, runsBefore rows j ≤ runsBefore rows K := fun j hj => runsBefore_mono hj
  unfold genEv38M
  mstep storeConstCell_spec (k := K) (dst := X)
  mstep storeConstCell_spec (k := b) (dst := X + 1)
  mstep storeConstCell_spec (k := F) (dst := X + 2)
  mstep storeConstCell_spec (k := 0) (dst := X + 3)
  mstep storeConstCell_spec (k := 0) (dst := X + 4)
  mstep storeConstCell_spec (k := P) (dst := X + 5)
  mstep storeConstCell_spec (k := Q) (dst := X + 6)
  mstep storeConstCell_spec (k := 3) (dst := X + 12)
  mstep storeConstCell_spec (k := b + K + 1) (dst := X + 13)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun j m1 => j ≤ K ∧ Holds m1 X (K - j) ∧ Holds m1 (X + 1) (b + j) ∧
      Holds m1 (X + 2) (F + j) ∧ Holds m1 (X + 3) (selPre38 sel rows j).length ∧
      Holds m1 (X + 4) (2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 5) (P + 2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 6) (Q + 2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 12) 3 ∧ Holds m1 (X + 13) (b + K + 1) ∧
      (∀ q < 2 * selRuns38 sel rows j,
        Holds m1 (P + q) ((rawEv38 (selPre38 sel rows j)).getD q (0, 0)).1 ∧
        Holds m1 (Q + q) ((rawEv38 (selPre38 sel rows j)).getD q (0, 0)).2) ∧
      Only (GenWr38 P Q X Tc) m m1)
    (fun j => K - j) (fun j => 81 * (K - j) + 77 * (RT - selRuns38 sel rows j))
    (by omega) ?_ ?_ (g := 0) ⟨Nat.zero_le _, by hread, by hread, by hread,
      by simp only [selPre38, List.range_zero, List.filter_nil, List.map_nil, List.length_nil]; hread,
      by simp only [selRuns38, selPre38, List.range_zero, List.filter_nil, List.map_nil,
        List.sum_nil]; hread,
      by simp only [selRuns38, selPre38, List.range_zero, List.filter_nil, List.map_nil,
        List.sum_nil]; hread,
      by simp only [selRuns38, selPre38, List.range_zero, List.filter_nil, List.map_nil,
        List.sum_nil]; hread,
      by hread, by hread,
      fun q hq => by simp [selRuns38, selPre38] at hq,
      by oframe [GenWr38] (Only.refl _ _)⟩) ?_
  · rintro j m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro j m1 u ⟨hj, a0, a1, a2, a3, a4, a5, a6, a12, a13, aw, o⟩ hu hz
    have hlt : j < K := by
      by_contra hc'
      rw [show K - j = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨s01, hsj⟩ := hs j hlt
    set S0 := selRuns38 sel rows j with hS0
    set i0 := (selPre38 sel rows j).length with hi0
    have rs1 := runsBefore_succ (rows := rows) hlt
    have mono1 := selRuns38_mono sel rows (show j + 1 ≤ K by omega)
    have succR := selRuns38_succ sel rows j
    rw [List.getD_eq_getElem _ _ hlt] at succR
    have rb1 := rbK (j + 1) (by omega)
    have fitRL : b + K + 1 + 3 * runsBefore rows K < 2 ^ w := rl.2.1
    have hRL' : b + K + 1 + 3 * runsBefore rows K ≤ P := hRL
    set rsj : List (ℕ × ℕ) := if sel j = 1 then rows[j] else [] with hrsj
    have lenRs : (runsBefore rows (j + 1) - runsBefore rows j) * sel j = rsj.length := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e, rs1]
    have rsLe : rsj.length ≤ rows[j].length := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e]
    have lenRs' : S0 + rsj.length = selRuns38 sel rows (j + 1) := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e] at succR ⊢ <;>
        omega
    have hb0 : Holds m1 (b + j) (runsBefore rows j) :=
      (o _ (by omega) (by unfold GenWr38; omega)).trans (rl.header (by omega))
    have hb1 : Holds m1 (b + j + 1) (runsBefore rows (j + 1)) :=
      (o _ (by omega) (by unfold GenWr38; omega)).trans (by
        have := rl.header (i := j + 1) (by omega); rwa [← Nat.add_assoc] at this)
    have hfj : Holds m1 (F + j) (sel j) := (o _ (by omega) (by unfold GenWr38; omega)).trans hsj
    set Sa := b + K + 1 + 3 * runsBefore rows j with hSa
    have rpw : RunPairWords m1 Sa rsj := by
      by_cases e : sel j = 1
      · simp only [hrsj, e, ite_true]
        exact rpw_frame38 (rl.row hlt) fun a h1 h2 => o _ (by omega) (by unfold GenWr38; omega)
      · simp only [hrsj, e, ite_false]; trivial
    unfold genOuterBody38
    mstep derefWordCell_spec (p := b + j) (off := 1) a1 hb1
    mstep derefWordCell_spec (p := b + j) (off := 0) (by hread) (by hread)
    mstep subCells_spec (a := runsBefore rows (j + 1)) (b := runsBefore rows j) (by hread)
      (by hread) (bLt := by omega) (le := by omega)
    mstep derefWordCell_spec (p := F + j) (off := 0) (by hread) (by hread)
    mstep mulCells_spec (a := runsBefore rows (j + 1) - runsBefore rows j) (b := sel j)
      (by hread) (by hread)
    mstep mulCells_spec (a := runsBefore rows j) (b := 3) (by hread) (by hread)
    mstep order74AddCells_spec (a := runsBefore rows j * 3) (b := b + K + 1) (by hread) (by hread)
    refine MemSpec.bind (genInner38_spec (X := X) (P := P) (Q := Q) (T := Tc) (S := Sa)
      (t0 := 2 * S0) (i := i0) (rs := rsj) hPQ hQX hX (by omega) (by omega)
      (rpw_frame38 rpw fun a h1 h2 => by hread)
      (by hread) (by hread) (by hread) (by rw [← lenRs]; hread)
      (by rw [hSa, show runsBefore rows j * 3 + (b + K + 1) = b + K + 1 + 3 * runsBefore rows j
        by ring]; hread) (by hread)) ?_
    rintro k3 m3 ⟨iw, i4, i5, i6, io, ik⟩
    have r3 : Holds m3 (X + 3) i0 := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r11 : Holds m3 (X + 11) (sel j) :=
      (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r1 : Holds m3 (X + 1) (b + j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r2 : Holds m3 (X + 2) (F + j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r0 : Holds m3 X (K - j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r12 : Holds m3 (X + 12) 3 := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r13 : Holds m3 (X + 13) (b + K + 1) :=
      (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    mstep order74AddCells_spec (a := i0) (b := sel j) r3 r11
    mstep addConstCell_spec (a := b + j) (k := 1) (by hread)
    mstep addConstCell_spec (a := F + j) (k := 1) (by hread)
    mlast subConstCell_spec (a := K - j) (k := 1) (by hread)
    have hev := rawEv38_selPre_succ sel rows j
    rw [List.getD_eq_getElem _ _ hlt, ← hrsj] at hev
    have hlen : (rawEv38 (selPre38 sel rows j)).length = 2 * S0 := by
      rw [rawEv38_length]; rfl
    have hsucc : (selPre38 sel rows (j + 1)).length = i0 + sel j := by
      rw [selPre38_succ]
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [e, hi0]
    refine ⟨j + 1, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by hread, by hread, fun q hq => ?_, ?_⟩,
      by omega, ?_⟩
    · rw [show K - (j + 1) = K - j - 1 by omega]; hread
    · rw [show b + (j + 1) = b + j + 1 by omega]; hread
    · rw [show F + (j + 1) = F + j + 1 by omega]; hread
    · rw [hsucc]; hread
    · rw [← lenRs']; have := i4; rw [show 2 * (S0 + rsj.length) = 2 * S0 + 2 * rsj.length by ring]
      hread
    · rw [← lenRs', show P + 2 * (S0 + rsj.length) = P + (2 * S0 + 2 * rsj.length) by ring]; hread
    · rw [← lenRs', show Q + 2 * (S0 + rsj.length) = Q + (2 * S0 + 2 * rsj.length) by ring]; hread
    · rw [hev]
      rw [← lenRs'] at hq
      rcases Nat.lt_or_ge q (2 * S0) with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        obtain ⟨w0, w1⟩ := aw q h
        have e0 := io (P + q) (by omega) (by unfold InnerWr38; omega)
        have e1 := io (Q + q) (by omega) (by unfold InnerWr38; omega)
        exact ⟨by hrd [e0], by hrd [e1]⟩
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen]
        obtain ⟨w0, w1⟩ := iw (q - 2 * S0) (by omega)
        rw [show P + 2 * S0 + (q - 2 * S0) = P + q by omega] at w0
        rw [show Q + 2 * S0 + (q - 2 * S0) = Q + q by omega] at w1
        exact ⟨by hread, by hread⟩
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.trans (Only.upd (Only.upd (Only.upd
        (Only.upd (Only.upd (Only.upd (Only.upd o ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
        (io.mono fun x hx => ?_)) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
        first | omega | (unfold GenWr38; omega) | (unfold InnerWr38 at hx; unfold GenWr38; omega)
    · have h1 := selRuns38_mono sel rows (show j + 1 ≤ K by omega)
      have h2 : S0 + rsj.length ≤ RT := by rw [hRT, lenRs']; exact h1
      clear_value RT S0 i0 Sa rsj
      have e1 : RT - S0 = (RT - (S0 + rsj.length)) + rsj.length := by omega
      have e2 : K - j = (K - (j + 1)) + 1 := by omega
      rw [e1, e2]
      omega
  · rintro k m' ⟨j, ⟨hj, a0, -, -, -, a4, -, -, -, -, aw, o⟩, hz, hk⟩
    have ej : j = K := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < K - j) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ej
    refine ⟨aw, a4, o, ?_⟩
    simp only [Nat.sub_zero] at hk
    have : selRuns38 sel rows 0 = 0 := by simp [selRuns38, selPre38]
    rw [this] at hk
    omega

end Gen2

@[expose] public def gatherBody38 (Y : ℕ) : Stmt :=
  .seq (derefWordCell (Y + 1) 0 (Y + 3))
  (.seq (order74OpCells .add (Y + 4) (Y + 3) (Y + 6))
  (.seq (derefWordCell (Y + 4) 0 (Y + 5))
  (.seq (storeWordDeref (Y + 5) (Y + 2) 0)
  (.seq (order74OpCells .add (Y + 4) (Y + 3) (Y + 7))
  (.seq (derefWordCell (Y + 4) 0 (Y + 5))
  (.seq (storeWordDeref (Y + 5) (Y + 2) 1)
  (.seq (addConstCell (Y + 1) (Y + 1) 1)
  (.seq (addConstCell (Y + 2) (Y + 2) 2) (subConstCell Y Y 1)))))))))

@[expose] public def gather38 (Y : ℕ) : Stmt := whileCell Y (gatherBody38 Y)

@[expose] public def GathWr38 (E Y T x : ℕ) : Prop := (E ≤ x ∧ x < E + 2 * T) ∨ (Y ≤ x ∧ x < Y + 8)

section Gather
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem gather38_spec {Y E P Q out T : ℕ} {ord : List ℕ} {ev : List (ℕ × ℕ)} {m : Mem w}
    (hlen : ord.length = T) (hord : ∀ r (h : r < ord.length), ord[r] < T)
    (hP : P + T ≤ E) (hQ : Q + T ≤ E) (hO : out + T ≤ E) (hE : E + 2 * T ≤ Y)
    (hY : Y + 8 < 2 ^ w)
    (mo : ∀ r (h : r < ord.length), Holds m (out + r) ord[r])
    (mp : ∀ i < T, Holds m (P + i) (ev.getD i (0, 0)).1 ∧ Holds m (Q + i) (ev.getD i (0, 0)).2)
    (y0 : Holds m Y T) (y1 : Holds m (Y + 1) out) (y2 : Holds m (Y + 2) E)
    (y6 : Holds m (Y + 6) P) (y7 : Holds m (Y + 7) Q) :
    MemSpec (gather38 Y) m fun k m' =>
      EvArr m' E (ord.map fun i => ev.getD i (0, 0)) ∧ Only (GathWr38 E Y T) m m' ∧
      k ≤ 71 * T + 3 := by
  unfold gather38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun r m1 => r ≤ T ∧ Holds m1 Y (T - r) ∧ Holds m1 (Y + 1) (out + r) ∧
      Holds m1 (Y + 2) (E + 2 * r) ∧ Holds m1 (Y + 6) P ∧ Holds m1 (Y + 7) Q ∧
      (∀ r' (h : r' < ord.length), r' < r →
        Holds m1 (E + 2 * r') (ev.getD ord[r'] (0, 0)).1 ∧
        Holds m1 (E + 2 * r' + 1) (ev.getD ord[r'] (0, 0)).2) ∧
      Only (GathWr38 E Y T) m m1)
    (fun r => T - r) (fun r => 71 * (T - r)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using y0, by simpa using y1, by simpa using y2, y6, y7,
      fun r' _ h => by omega, Only.refl _ _⟩) ?_
  · rintro r m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro r m1 u ⟨hr, a0, a1, a2, a6, a7, aw, o⟩ hu hz
    have hlt : r < T := by
      by_contra hc
      rw [show T - r = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    have hr' : r < ord.length := by omega
    have ho := hord r hr'
    have bo : Holds m1 (out + r) ord[r] :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans (mo r hr')
    obtain ⟨p0, q0⟩ := mp ord[r] ho
    have bp : Holds m1 (P + ord[r]) (ev.getD ord[r] (0, 0)).1 :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans p0
    have bq : Holds m1 (Q + ord[r]) (ev.getD ord[r] (0, 0)).2 :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans q0
    unfold gatherBody38
    mstep derefWordCell_spec (p := out + r) (off := 0) a1 bo
    mstep order74AddCells_spec (a := ord[r]) (b := P) (by hread) (by hread)
    mstep derefWordCell_spec (p := ord[r] + P) (off := 0)
      (v := BitVec.ofNat w (ev.getD ord[r] (0, 0)).1) (by hread)
      (by rw [show ord[r] + P + 0 = P + ord[r] by omega]; hread)
    mstep storeWordDeref_spec (p := E + 2 * r) (off := 0) (by hread) (by hread)
    mstep order74AddCells_spec (a := ord[r]) (b := Q) (by hread) (by hread)
    mstep derefWordCell_spec (p := ord[r] + Q) (off := 0)
      (v := BitVec.ofNat w (ev.getD ord[r] (0, 0)).2) (by hread)
      (by rw [show ord[r] + Q + 0 = Q + ord[r] by omega]; hread)
    mstep storeWordDeref_spec (p := E + 2 * r) (off := 1) (by hread) (by hread)
    mstep addConstCell_spec (a := out + r) (k := 1) (by hread)
    mstep addConstCell_spec (a := E + 2 * r) (k := 2) (by hread)
    mlast subConstCell_spec (a := T - r) (k := 1) (by hread)
    refine ⟨r + 1, ⟨by omega, ?_, ?_, ?_, by hread, by hread, fun r' h hr1 => ?_, ?_⟩,
      by omega, by omega⟩
    · rw [show T - (r + 1) = T - r - 1 by omega]; hread
    · rw [show out + (r + 1) = out + r + 1 by omega]; hread
    · rw [show E + 2 * (r + 1) = E + 2 * r + 2 by ring]; hread
    · rcases Nat.lt_or_ge r' r with h' | h'
      · obtain ⟨w0, w1⟩ := aw r' h h'
        exact ⟨by hread, by hread⟩
      · obtain rfl : r' = r := by omega
        exact ⟨by hread, by hread⟩
    · oframe [GathWr38] o
  · rintro k m' ⟨r, ⟨hr, a0, -, -, -, -, aw, o⟩, hz, hk⟩
    have er : r = T := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < T - r) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst er
    refine ⟨fun t ht => ?_, o, by simpa using hk⟩
    rw [List.length_map] at ht
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    exact aw t ht (by omega)

end Gather

@[expose] public def evBuild38 (b F k C P a bb out Q E X Y R : ℕ) : Stmt :=
  .seq (genEv38M X b F k P Q)
  (.seq (copyWordCell (X + 4) C)
  (.seq (storeConstCell 0 (C + 1))
  (.seq (storeConstCell P (C + 2))
  (.seq (storeConstCell P (C + 3))
  (.seq (storeConstCell R (C + 4))
  (.seq (storeConstCell a (C + 5))
  (.seq (storeConstCell bb (C + 6))
  (.seq (storeConstCell out (C + 7))
  (.seq (order74SortProgram C)
  (.seq (copyWordCell (X + 4) Y)
  (.seq (storeConstCell out (Y + 1))
  (.seq (storeConstCell E (Y + 2))
  (.seq (storeConstCell P (Y + 6))
  (.seq (storeConstCell Q (Y + 7)) (gather38 Y)))))))))))))))

public structure EvbLay38 (w b k F C P a bb out Q E X Y Tc RT0 : ℕ) : Prop where
  rl : b + k + 1 + 3 * RT0 ≤ C
  fl : F + k ≤ C
  cp : C + 14 ≤ P
  pa : P + Tc + 1 ≤ a
  ab : a + Tc + 3 ≤ bb
  bo : bb + Tc + 2 ≤ out
  oq : out + 3 * Tc ≤ Q
  qe : Q + Tc ≤ E
  ex : E + 2 * Tc ≤ X
  xy : X + 14 ≤ Y
  yw : Y + 8 < 2 ^ w

theorem selPre38_mem {sel : ℕ → ℕ} {rows : List (List (ℕ × ℕ))} {j : ℕ} {r : List (ℕ × ℕ)}
    (h : r ∈ selPre38 sel rows j) : r ∈ rows ∨ r = [] := by
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 h
  rcases Nat.lt_or_ge j' rows.length with h' | h'
  · rw [List.getD_eq_getElem _ _ h']; exact Or.inl (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ h']; exact Or.inr rfl

section Build
variable {w : ℕ}

set_option maxHeartbeats 16000000 in

public theorem evBuild38_spec {b F C P a bb out Q E X Y R Tc N : ℕ}
    {rows : List (List (ℕ × ℕ))} {sel : ℕ → ℕ} {m : Mem w}
    (lay : EvbLay38 w b rows.length F C P a bb out Q E X Y Tc (runsBefore rows rows.length))
    (rl : RowList74 m b rows) (hs : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m (F + j) (sel j))
    (hc : ∀ r ∈ rows, CanonicalRuns r) (hN : ∀ r ∈ rows, ∀ x ∈ r, x.2 ≤ N)
    (hT : 2 * selRuns38 sel rows rows.length ≤ Tc)
    (hR : (N + 1) * (2 * selRuns38 sel rows rows.length) ≤ 2 ^ R) (hRw : R ≤ w) :
    MemSpec (evBuild38 b F rows.length C P a bb out Q E X Y R) m fun k m' =>
      EvArr m' E (evOfRuns38 (selPre38 sel rows rows.length)) ∧
      (evOfRuns38 (selPre38 sel rows rows.length)).length =
        2 * selRuns38 sel rows rows.length ∧
      Only (fun x => C ≤ x ∧ x < Y + 8) m m' ∧
      k ≤ 81 * rows.length + 77 * selRuns38 sel rows rows.length +
        (20 * (2 * selRuns38 sel rows rows.length) + 23) * R +
        257 * (2 * selRuns38 sel rows rows.length) + 115 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := lay
  set T := 2 * selRuns38 sel rows rows.length with hTd
  set ev := rawEv38 (selPre38 sel rows rows.length) with hev
  have evlen : ev.length = T := by rw [hev, rawEv38_length]; rfl
  have hcs : ∀ r ∈ selPre38 sel rows rows.length, CanonicalRuns r := fun r hr => by
    rcases selPre38_mem hr with h | rfl
    · exact hc r h
    · exact ⟨by simp, List.Pairwise.nil⟩
  have hpos : ∀ i < T, (ev.getD i (0, 0)).1 ≤ N := by
    intro i hi
    have hiv : i < ev.length := by rw [evlen]; exact hi
    rw [List.getD_eq_getElem _ _ hiv]
    obtain ⟨-, x, hx, hx'⟩ := mem_rawEv38 (List.getElem_mem hiv)
    have hm : (selPre38 sel rows rows.length).getD ev[i].2 [] ∈ selPre38 sel rows rows.length ∨
        (selPre38 sel rows rows.length).getD ev[i].2 [] = [] := by
      rcases Nat.lt_or_ge ev[i].2 (selPre38 sel rows rows.length).length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact Or.inl (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ h]; exact Or.inr rfl
    rcases hm with hm | hm
    · rcases selPre38_mem hm with h | h
      · have := hN _ h x hx
        have := (hc _ h).1 x hx
        omega
      · rw [h] at hx; simp at hx
    · rw [hm] at hx; simp at hx
  unfold evBuild38
  refine MemSpec.bind (genEv38M_spec (Tc := Tc) (by omega) (by omega) (by omega) (by omega)
    (by omega) hT rl hs) ?_
  rintro k1 m1 ⟨gw, g4, go, gk⟩
  mstep copyWordCell_spec (src := X + 4) (dst := C) g4
  mstep storeConstCell_spec (k := 0) (dst := C + 1)
  mstep storeConstCell_spec (k := P) (dst := C + 2)
  mstep storeConstCell_spec (k := P) (dst := C + 3)
  mstep storeConstCell_spec (k := R) (dst := C + 4)
    (kFits := lt_of_le_of_lt hRw Nat.lt_two_pow_self)
  mstep storeConstCell_spec (k := a) (dst := C + 5)
  mstep storeConstCell_spec (k := bb) (dst := C + 6)
  mstep storeConstCell_spec (k := out) (dst := C + 7)
  refine MemSpec.bind (order74Sort_spec (k := T) (s := 0) (A := P) (B := P) (R := R) (a := a)
    (b := bb) (out := out) (hi := fun i => (ev.getD i (0, 0)).1)
    (lo := fun i => (ev.getD i (0, 0)).1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hRw (keysFit38 hpos hR) (by hread) (by hread) (by hread) (by hread)
    (by hread) (by hread) (by hread) (by hread)
    (fun i hi => by have := (gw i (by omega)).1; hread)
    (fun i hi => by have := (gw i (by omega)).1; hread)) ?_
  rintro k2 m2 ⟨ord, hst, hout, same, frame, k2le⟩
  have fr (i : ℕ) (h1 : i < 2 ^ w) (h2 : C + 14 ≤ i) (h3 : i < a - 1 ∨ bb + T + 2 ≤ i)
      (h4 : i < out ∨ out + 3 * T ≤ i) := frame i h1 h2 h3 h4
  have m24 : Holds m2 (X + 4) T := (fr _ (by omega) (by omega) (by omega) (by omega)).trans
    (by hread)
  mstep copyWordCell_spec (src := X + 4) (dst := Y) m24
  mstep storeConstCell_spec (k := out) (dst := Y + 1)
  mstep storeConstCell_spec (k := E) (dst := Y + 2)
  mstep storeConstCell_spec (k := P) (dst := Y + 6)
  mstep storeConstCell_spec (k := Q) (dst := Y + 7)
  have olen : ord.length = T := hst.length
  refine MemSpec.mono (gather38_spec (Y := Y) (E := E) (P := P) (Q := Q) (out := out) (T := T)
    (ord := ord) (ev := ev) olen (fun r h => List.mem_range.1 (hst.1.mem_iff.1
      (List.getElem_mem h))) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r h => by have := (hout r h).1; hread)
    (fun i hi => ⟨by
        have := (fr (P + i) (by omega) (by omega) (by omega) (by omega)).trans
          (show Holds _ (P + i) _ by have := (gw i hi).1; hread)
        hread,
      by
        have := (fr (Q + i) (by omega) (by omega) (by omega) (by omega)).trans
          (show Holds _ (Q + i) _ by have := (gw i hi).2; hread)
        hread⟩)
    (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro k3 m3 ⟨ea, ga, gk3⟩
  have key : IsStableOrder (fun i => (ev.getD i (0, 0)).1) ev.length ord := by
    rw [evlen]
    have e : (fun i => (fun i => (ev.getD i (0, 0)).1) i * 0 + (fun i => (ev.getD i (0, 0)).1) i) =
        fun i => (ev.getD i (0, 0)).1 := by funext i; simp
    rw [← e]; exact hst
  rw [hev, stable_eq_evOfRuns38 hcs (by rw [← hev]; exact key)] at ea
  refine ⟨ea, by rw [evOfRuns38_length]; rfl, ?_, by omega⟩
  intro i fi ni
  simp only [not_and_or, not_le, not_lt] at ni
  have g3 := ga i fi (by unfold GathWr38; omega)
  rw [g3]
  simp (disch := omega) only [cellUpdate_other]
  rcases ni with ni | ni
  · rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact go i fi (by unfold GenWr38; omega)
  · rw [fr i fi (by omega) (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact go i fi (by unfold GenWr38; omega)

end Build

public theorem evBuild38_in_frame {n t g C Y x : ℕ} (hC : wsBase38 n ≤ C)
    (hY : Y + 8 ≤ segBase n (wsSeg38 + 1)) (h : C ≤ x ∧ x < Y + 8) :
    denseUnionWrites38 n t g x :=
  Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

public theorem evBuild38_realFree (b F k C P a bb out Q E X Y R : ℕ) :
    (evBuild38 b F k C P a bb out Q E X Y R).RealFree = true := rfl

public theorem mulCells_eq_wordOpCells38 (d a b : ℕ) : mulCells d a b = wordOpCells .mul d a b :=
  rfl

public theorem order74OpCells_eq_wordOpCells38 (op : WordBinaryOp) (d a b : ℕ) :
    order74OpCells op d a b = wordOpCells op d a b := rfl

public theorem evBuild38_safe {w : ℕ} (U : Catalogue w) {b F C P a bb out Q E X Y R Tc N : ℕ}
    {rows : List (List (ℕ × ℕ))} {sel : ℕ → ℕ} {m : Mem w}
    (lay : EvbLay38 w b rows.length F C P a bb out Q E X Y Tc (runsBefore rows rows.length))
    (rl : RowList74 m b rows) (hs : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m (F + j) (sel j))
    (hc : ∀ r ∈ rows, CanonicalRuns r) (hN : ∀ r ∈ rows, ∀ x ∈ r, x.2 ≤ N)
    (hT : 2 * selRuns38 sel rows rows.length ≤ Tc)
    (hR : (N + 1) * (2 * selRuns38 sel rows rows.length) ≤ 2 ^ R) (hRw : R ≤ w) :
    SafeAtG U (evBuild38 b F rows.length C P a bb out Q E X Y R) m :=
  SafeAtG.of_realFree_memSpec (evBuild38_realFree _ _ _ _ _ _ _ _ _ _ _ _ _)
    (evBuild38_spec lay rl hs hc hN hT hR hRw)

@[expose] public def regRows38 : List (List (ℕ × ℕ)) := [[(0, 2)], [(1, 3)]]

public theorem regEv38 : evOfRuns38 regRows38 = [(0, 0), (1, 1), (2, 0), (3, 1)] :=
  evOfRuns38_eq_of (by simp [regRows38, CanonicalRuns]) (by decide) (by simp [EvLt])

public theorem regCols38 :
    (List.range 3).map (fun s => (pre (evOfRuns38 regRows38) (s + 1) 0,
      pre (evOfRuns38 regRows38) (s + 1) 1)) = [(true, false), (true, true), (false, true)] := by
  rw [regEv38]; decide

end BeyondImp038EventBuild

#print axioms BeyondImp038EventBuild.evOfRuns38_sorted
#print axioms BeyondImp038EventBuild.evOfRuns38_length
#print axioms BeyondImp038EventBuild.mem_evOfRuns38
#print axioms BeyondImp038EventBuild.pre_evOfRuns38
#print axioms BeyondImp038EventBuild.pre_evOfRuns38_local
#print axioms BeyondImp038EventBuild.evA38_spec
#print axioms BeyondImp038EventBuild.evB38_spec
#print axioms BeyondImp038EventBuild.evKeys38_fit
#print axioms BeyondImp038EventBuild.stable_eq_evOfRuns38
#print axioms BeyondImp038EventBuild.evOfRuns38_eq_of
#print axioms BeyondImp038EventBuild.keysFit38
#print axioms BeyondImp038EventBuild.genInner38_spec
#print axioms BeyondImp038EventBuild.genEv38M_spec
#print axioms BeyondImp038EventBuild.gather38_spec
#print axioms BeyondImp038EventBuild.evBuild38_spec
#print axioms BeyondImp038EventBuild.evBuild38_in_frame
#print axioms BeyondImp038EventBuild.evBuild38_realFree
#print axioms BeyondImp038EventBuild.evBuild38_safe
#print axioms BeyondImp038EventBuild.regEv38
#print axioms BeyondImp038EventBuild.regCols38
