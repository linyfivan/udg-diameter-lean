module

public import Imp01BoundaryAudit
public import Imp02CanonicalTreeAudit
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ImproveAudit

open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

@[expose] public def posSet (σ : ℕ → α) (N : ℕ) (p : α → Prop) [DecidablePred p] : Finset ℕ :=
  (range N).filter (fun i => p (σ i))

@[expose] public def exactPos (σ : ℕ → α) (N : ℕ) (S : Finset α) : Finset ℕ :=
  posSet σ N (· ∈ S)

@[expose] public def predPos (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) : Finset ℕ :=
  posSet σ N (fun x => pr x ∈ S)

@[expose] public def IsExc (pr : α → α) (S : Finset α) (x : α) : Prop := ¬ (x ∈ S ↔ pr x ∈ S)

public instance (pr : α → α) (S : Finset α) : DecidablePred (IsExc pr S) := fun x => by
  unfold IsExc; infer_instance

@[expose] public def excPos (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) : Finset ℕ :=
  posSet σ N (IsExc pr S)

omit [DecidableEq α] in
public theorem posSet_subset (σ : ℕ → α) (N : ℕ) (p : α → Prop) [DecidablePred p] :
    posSet σ N p ⊆ range N := filter_subset _ _

public theorem predPos_symmDiff_exactPos (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) :
    predPos σ N pr S ∆ exactPos σ N S = excPos σ N pr S := by
  ext i
  simp only [mem_symmDiff, predPos, exactPos, excPos, posSet, Finset.mem_filter]
  unfold IsExc
  tauto

public theorem bd_excPos (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) :
    bd (excPos σ N pr S) = bd (predPos σ N pr S) ∆ bd (exactPos σ N S) := by
  rw [← predPos_symmDiff_exactPos, bd_symmDiff]

public theorem excPos_unique {σ : ℕ → α} {N : ℕ} {pr : α → α} {S : Finset α} {X : Finset ℕ}
    (h : bd X = bd (predPos σ N pr S) ∆ bd (exactPos σ N S)) : X = excPos σ N pr S :=
  bd_injective (h.trans (bd_excPos σ N pr S).symm)

public theorem card_bd_predPos_le (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) :
    (bd (predPos σ N pr S)).card ≤
      (bd (exactPos σ N S)).card + 2 * (excPos σ N pr S).card := by
  have := card_bd_le_hamming (exactPos σ N S) (predPos σ N pr S)
  rwa [symmDiff_comm, predPos_symmDiff_exactPos] at this

public theorem card_bd_excPos_le (σ : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) :
    (bd (excPos σ N pr S)).card ≤ (bd (predPos σ N pr S)).card + (bd (exactPos σ N S)).card := by
  rw [bd_excPos]
  exact (card_le_card symmDiff_le_sup).trans (card_union_le _ _)

public structure SameGround (lam mu : ℕ → α) (N : ℕ) (pos : α → ℕ) : Prop where
  pos_mu : ∀ j < N, pos (mu j) = j
  lam_inj : ∀ i i', i < N → i' < N → lam i = lam i' → i = i'
  lam_in : ∀ i < N, ∃ j < N, mu j = lam i
  mu_in : ∀ j < N, ∃ i < N, lam i = mu j

public theorem excPos_remap {lam mu : ℕ → α} {N : ℕ} {pos : α → ℕ} (g : SameGround lam mu N pos)
    (pr : α → α) (S : Finset α) :
    (excPos lam N pr S).image (fun i => pos (lam i)) = excPos mu N pr S := by
  ext j
  simp only [mem_image, excPos, posSet, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, he⟩, rfl⟩
    obtain ⟨j, hj, hmu⟩ := g.lam_in i hi
    rw [← hmu, g.pos_mu j hj]
    exact ⟨hj, hmu ▸ he⟩
  · rintro ⟨hj, he⟩
    obtain ⟨i, hi, hlam⟩ := g.mu_in j hj
    exact ⟨i, ⟨hi, hlam ▸ he⟩, by rw [hlam, g.pos_mu j hj]⟩

omit [DecidableEq α] in
public theorem pos_lam_injOn {lam mu : ℕ → α} {N : ℕ} {pos : α → ℕ} (g : SameGround lam mu N pos)
    {i i' : ℕ} (hi : i < N) (hi' : i' < N) (h : pos (lam i) = pos (lam i')) : i = i' := by
  obtain ⟨j, hj, hmu⟩ := g.lam_in i hi
  obtain ⟨j', hj', hmu'⟩ := g.lam_in i' hi'
  rw [← hmu, ← hmu', g.pos_mu j hj, g.pos_mu j' hj'] at h
  subst h
  exact g.lam_inj i i' hi hi' (hmu.symm.trans hmu')

public theorem card_excPos_remap {lam mu : ℕ → α} {N : ℕ} {pos : α → ℕ}
    (g : SameGround lam mu N pos) (pr : α → α) (S : Finset α) :
    (excPos lam N pr S).card = (excPos mu N pr S).card := by
  rw [← excPos_remap g pr S, card_image_of_injOn]
  intro i hi i' hi' h
  have hi := mem_range.mp (posSet_subset _ _ _ hi)
  have hi' := mem_range.mp (posSet_subset _ _ _ hi')
  exact pos_lam_injOn g hi hi' h

@[expose] public def oddPart (l : List ℕ) : Finset ℕ := l.toFinset.filter (fun i => l.count i % 2 = 1)

public theorem mem_oddPart {l : List ℕ} {i : ℕ} : i ∈ oddPart l ↔ l.count i % 2 = 1 := by
  unfold oddPart
  rw [mem_filter, List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨List.count_pos_iff.mp (by omega), h⟩

public theorem oddPart_append (l₁ l₂ : List ℕ) : oddPart (l₁ ++ l₂) = oddPart l₁ ∆ oddPart l₂ := by
  ext i
  simp only [mem_symmDiff, mem_oddPart, List.count_append]
  omega

public theorem oddPart_of_nodup {l : List ℕ} (h : l.Nodup) : oddPart l = l.toFinset := by
  ext i
  rw [mem_oddPart, List.mem_toFinset, h.count]
  split_ifs with hm <;> simp [hm]

public theorem oddPart_toggles : ∀ (es : List ℕ), es.Nodup →
    oddPart (es.flatMap (fun e => [e, e + 1])) = bd es.toFinset
  | [], _ => by simp [oddPart]
  | e :: es, h => by
    rw [List.nodup_cons] at h
    have h2 : oddPart [e, e + 1] = {e, e + 1} := by
      rw [oddPart_of_nodup (by simp)]
      ext x
      simp
    rw [List.flatMap_cons, oddPart_append, oddPart_toggles es h.2, h2, List.toFinset_cons]
    have hins : insert e es.toFinset = {e} ∆ es.toFinset := by
      ext x
      simp only [mem_insert, mem_symmDiff, mem_singleton, List.mem_toFinset]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl ⟨rfl, h.1⟩
        · by_cases hxe : x = e
          · subst hxe; exact absurd hx h.1
          · exact Or.inr ⟨hx, hxe⟩
      · rintro (⟨rfl, _⟩ | ⟨hx, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hx
    rw [hins, bd_symmDiff, bd_singleton]

public theorem conversion_exact (mu : ℕ → α) (N : ℕ) (pr : α → α) (S : Finset α) (es : List ℕ)
    (hnd : es.Nodup) (hes : es.toFinset = excPos mu N pr S) :
    oddPart ((bd (predPos mu N pr S)).toList ++ es.flatMap (fun e => [e, e + 1])) =
      bd (exactPos mu N S) := by
  rw [oddPart_append, oddPart_of_nodup (nodup_toList _), toList_toFinset, oddPart_toggles es hnd,
    hes, ← bd_symmDiff, ← predPos_symmDiff_exactPos, symmDiff_symmDiff_cancel_left]

public theorem conversion_exact_from_source {lam mu : ℕ → α} {N : ℕ} {pos : α → ℕ}
    (g : SameGround lam mu N pos) (pr : α → α) (S : Finset α) (X : Finset ℕ)
    (hX : bd X = bd (predPos lam N pr S) ∆ bd (exactPos lam N S)) :
    oddPart ((bd (predPos mu N pr S)).toList ++
        (X.toList.map (fun i => pos (lam i))).flatMap (fun e => [e, e + 1])) =
      bd (exactPos mu N S) := by
  have hXe := excPos_unique hX
  subst hXe
  apply conversion_exact
  · refine List.Nodup.map_on (fun i hi i' hi' h => ?_) (nodup_toList _)
    have hi := mem_range.mp (posSet_subset _ _ _ (mem_toList.mp hi))
    have hi' := mem_range.mp (posSet_subset _ _ _ (mem_toList.mp hi'))
    exact pos_lam_injOn g hi hi' h
  · rw [← excPos_remap g]
    ext j
    simp [List.mem_map, mem_image]

public theorem conversion_list_length {lam mu : ℕ → α} {N : ℕ} {pos : α → ℕ}
    (g : SameGround lam mu N pos) (pr : α → α) (S : Finset α) :
    ((bd (predPos mu N pr S)).toList ++
        ((excPos lam N pr S).toList.map (fun i => pos (lam i))).flatMap (fun e => [e, e + 1])).length
      ≤ (bd (exactPos mu N S)).card + 4 * (excPos mu N pr S).card := by
  have hlen : ∀ l : List ℕ, (l.flatMap (fun e => [e, e + 1])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih]; ring
  rw [List.length_append, length_toList, hlen, List.length_map, length_toList,
    card_excPos_remap g]
  have := card_bd_predPos_le mu N pr S
  omega

@[expose] public def repVec (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (i : ℕ) :
    ℕ → Bool := fun s => decide (i < N ∧ pr (σ i) ∈ F s)

@[expose] public def prevVec (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (i : ℕ) :
    ℕ → Bool := fun s => decide (0 < i ∧ i - 1 < N ∧ pr (σ (i - 1)) ∈ F s)

public theorem mem_bd_predPos_iff (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (i s : ℕ) :
    i ∈ bd (predPos σ N pr (F s)) ↔ prevVec σ N pr F i s ≠ repVec σ N pr F i s := by
  simp only [mem_bd, PrevIn, predPos, posSet, mem_filter, mem_range, prevVec, repVec, ne_eq,
    decide_eq_decide]
  tauto

public theorem diffList_repVec (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (H i : ℕ) :
    diffList (prevVec σ N pr F i) (repVec σ N pr F i) H 0 =
      (List.range (2 ^ H)).filter (fun s => decide (i ∈ bd (predPos σ N pr (F s)))) := by
  rw [diffList_root]
  congr 1
  funext s
  exact decide_eq_decide.mpr (mem_bd_predPos_iff σ N pr F i s).symm

public theorem length_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun s => decide (p s))).length = ((range n).filter p).card := rfl

public theorem sum_card_diffList (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (H : ℕ) :
    ∑ i ∈ range (N + 1), (diffList (prevVec σ N pr F i) (repVec σ N pr F i) H 0).length =
      ∑ s ∈ range (2 ^ H), (bd (predPos σ N pr (F s))).card := by
  simp only [diffList_repVec, length_filter_range, card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr]
  exact bd_subset_range (posSet_subset _ _ _)

public theorem sum_diffVisits_le (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (H : ℕ) :
    ∑ i ∈ range (N + 1), diffVisits (prevVec σ N pr F i) (repVec σ N pr F i) H 0 ≤
      2 * H * ∑ s ∈ range (2 ^ H), (bd (predPos σ N pr (F s))).card + (N + 1) := by
  calc ∑ i ∈ range (N + 1), diffVisits (prevVec σ N pr F i) (repVec σ N pr F i) H 0
      ≤ ∑ i ∈ range (N + 1),
          (2 * H * (diffList (prevVec σ N pr F i) (repVec σ N pr F i) H 0).length + 1) :=
        Finset.sum_le_sum (fun i _ => diffVisits_le _ _ H 0)
    _ = 2 * H * ∑ s ∈ range (2 ^ H), (bd (predPos σ N pr (F s))).card + (N + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_diffList]
        simp

public theorem sum_bd_predPos_le (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (M : ℕ) :
    ∑ s ∈ range M, (bd (predPos σ N pr (F s))).card ≤
      ∑ s ∈ range M, ((bd (exactPos σ N (F s))).card + 2 * (excPos σ N pr (F s)).card) :=
  Finset.sum_le_sum (fun s _ => card_bd_predPos_le σ N pr (F s))

#print axioms bd_excPos
#print axioms excPos_unique
#print axioms card_bd_predPos_le
#print axioms excPos_remap
#print axioms card_excPos_remap
#print axioms conversion_exact
#print axioms conversion_exact_from_source
#print axioms conversion_list_length
#print axioms diffList_repVec
#print axioms sum_card_diffList
#print axioms sum_diffVisits_le
#print axioms sum_bd_predPos_le

end ImproveAudit
