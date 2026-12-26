module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.SymmDiff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

namespace ImproveAudit

open Finset
open scoped symmDiff

@[expose] public def PrevIn (S : Finset ℕ) (i : ℕ) : Prop := 0 < i ∧ i - 1 ∈ S

public instance (S : Finset ℕ) (i : ℕ) : Decidable (PrevIn S i) := by
  unfold PrevIn; infer_instance

@[expose] public def bd (S : Finset ℕ) : Finset ℕ :=
  (S ∪ S.image (· + 1)).filter (fun i => ¬ (i ∈ S ↔ PrevIn S i))

public theorem mem_bd {S : Finset ℕ} {i : ℕ} : i ∈ bd S ↔ ¬ (i ∈ S ↔ PrevIn S i) := by
  unfold bd
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [mem_union, mem_image]
  by_cases hi : i ∈ S
  · exact Or.inl hi
  · have hp : PrevIn S i := by tauto
    exact Or.inr ⟨i - 1, hp.2, by have := hp.1; omega⟩

public theorem bd_subset (S : Finset ℕ) : bd S ⊆ S ∪ S.image (· + 1) := filter_subset _ _

public theorem bd_subset_range {S : Finset ℕ} {m : ℕ} (h : S ⊆ range m) : bd S ⊆ range (m + 1) := by
  intro i hi
  rcases mem_union.mp (bd_subset S hi) with hi | hi
  · have := mem_range.mp (h hi); exact mem_range.mpr (by omega)
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    have := mem_range.mp (h ha); exact mem_range.mpr (by omega)

public theorem card_bd_le (S : Finset ℕ) : (bd S).card ≤ 2 * S.card := by
  calc (bd S).card ≤ (S ∪ S.image (· + 1)).card := card_le_card (bd_subset S)
    _ ≤ S.card + (S.image (· + 1)).card := card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
    _ = 2 * S.card := by omega

public theorem prevIn_symmDiff {S T : Finset ℕ} {i : ℕ} :
    PrevIn (S ∆ T) i ↔ ¬ (PrevIn S i ↔ PrevIn T i) := by
  unfold PrevIn
  rw [mem_symmDiff]
  tauto

public theorem bd_symmDiff (S T : Finset ℕ) : bd (S ∆ T) = bd S ∆ bd T := by
  ext i
  simp only [mem_symmDiff, mem_bd, prevIn_symmDiff]
  tauto

@[simp] public theorem bd_empty : bd ∅ = ∅ := by
  ext i
  simp [mem_bd, PrevIn]

public theorem min'_mem_bd {S : Finset ℕ} (hS : S.Nonempty) : S.min' hS ∈ bd S := by
  have hj := S.min'_mem hS
  have hp : ¬ PrevIn S (S.min' hS) := fun ⟨_, mem⟩ => by
    have := S.min'_le _ mem; omega
  exact mem_bd.mpr (by tauto)

public theorem bd_eq_empty_iff {S : Finset ℕ} : bd S = ∅ ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    have hm := min'_mem_bd (nonempty_iff_ne_empty.mpr hne)
    rw [h] at hm
    simp at hm
  · rintro rfl
    exact bd_empty

public theorem bd_injective : Function.Injective bd := by
  intro S T h
  have : bd (S ∆ T) = ∅ := by rw [bd_symmDiff, h, symmDiff_self, bot_eq_empty]
  rw [bd_eq_empty_iff, ← bot_eq_empty, symmDiff_eq_bot] at this
  exact this

public theorem bd_singleton (j : ℕ) : bd {j} = {j, j + 1} := by
  ext i
  simp only [mem_bd, PrevIn, mem_singleton, mem_insert]
  omega

public theorem bd_flip (S : Finset ℕ) (j : ℕ) : bd (S ∆ {j}) = bd S ∆ {j, j + 1} := by
  rw [bd_symmDiff, bd_singleton]

public theorem bd_symmDiff_eq (B P : Finset ℕ) : bd P ∆ bd B = bd (B ∆ P) := by
  rw [bd_symmDiff, symmDiff_comm]

public theorem card_bd_le_hamming (B P : Finset ℕ) :
    (bd P).card ≤ (bd B).card + 2 * (B ∆ P).card := by
  have hP : bd P = bd B ∆ bd (B ∆ P) := by
    rw [← bd_symmDiff, symmDiff_symmDiff_cancel_left]
  rw [hP]
  calc (bd B ∆ bd (B ∆ P)).card ≤ (bd B ∪ bd (B ∆ P)).card :=
        card_le_card (symmDiff_le_sup (a := bd B) (b := bd (B ∆ P)))
    _ ≤ (bd B).card + (bd (B ∆ P)).card := card_union_le _ _
    _ ≤ (bd B).card + 2 * (B ∆ P).card := Nat.add_le_add_left (card_bd_le _) _

@[expose] public def starts (S : Finset ℕ) : Finset ℕ := (bd S).filter (· ∈ S)

@[expose] public def ends (S : Finset ℕ) : Finset ℕ := (bd S).filter (· ∉ S)

public theorem mem_starts {S : Finset ℕ} {i : ℕ} : i ∈ starts S ↔ i ∈ S ∧ ¬ PrevIn S i := by
  unfold starts
  rw [mem_filter, mem_bd]
  tauto

public theorem mem_ends {S : Finset ℕ} {i : ℕ} : i ∈ ends S ↔ i ∉ S ∧ PrevIn S i := by
  unfold ends
  rw [mem_filter, mem_bd]
  tauto

public theorem card_bd_eq_starts_add_ends (S : Finset ℕ) :
    (bd S).card = (starts S).card + (ends S).card :=
  (card_filter_add_card_filter_not _).symm

public theorem starts_card_eq_ends_card (S : Finset ℕ) : (starts S).card = (ends S).card := by
  obtain ⟨m, hm⟩ := S.exists_nat_subset_range
  have hbd := bd_subset_range hm
  let F : ℕ → ℤ := fun i => if PrevIn S i then 1 else 0
  have tele : ∑ i ∈ range (m + 1), (F (i + 1) - F i) = 0 := by
    rw [Finset.sum_range_sub]
    have h0 : ¬ PrevIn S 0 := fun h => by have := h.1; omega
    have hm1 : ¬ PrevIn S (m + 1) := fun h => by
      have := mem_range.mp (hm h.2); omega
    simp [F, h0, hm1]
  have pointwise : ∀ i, F (i + 1) - F i =
      (if i ∈ starts S then 1 else 0) - (if i ∈ ends S then 1 else 0) := by
    intro i
    have hFi : (PrevIn S (i + 1)) ↔ i ∈ S := by
      unfold PrevIn; simp
    simp only [F, mem_starts, mem_ends]
    by_cases hi : i ∈ S <;> by_cases hp : PrevIn S i <;> simp [hFi, hi, hp]
  rw [Finset.sum_congr rfl (fun i _ => pointwise i), Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole] at tele
  have hs : (range (m + 1)).filter (· ∈ starts S) = starts S := by
    rw [filter_mem_eq_inter, inter_eq_right]
    exact (filter_subset _ _).trans hbd
  have he : (range (m + 1)).filter (· ∈ ends S) = ends S := by
    rw [filter_mem_eq_inter, inter_eq_right]
    exact (filter_subset _ _).trans hbd
  rw [hs, he] at tele
  omega

public theorem card_bd_eq (S : Finset ℕ) : (bd S).card = 2 * (starts S).card := by
  rw [card_bd_eq_starts_add_ends, ← starts_card_eq_ends_card]
  omega

@[expose] public def Covers (L : List (ℕ × ℕ)) (S : Finset ℕ) : Prop :=
  ∀ i, i ∈ S ↔ ∃ p ∈ L, p.1 ≤ i ∧ i < p.2

public theorem starts_subset_lefts {L : List (ℕ × ℕ)} {S : Finset ℕ} (h : Covers L S) :
    starts S ⊆ (L.map Prod.fst).toFinset := by
  intro s hs
  obtain ⟨sS, sp⟩ := mem_starts.mp hs
  obtain ⟨p, pL, ps, sp2⟩ := (h s).mp sS
  have heq : p.1 = s := by
    by_contra hne
    exact sp ⟨by omega, (h (s - 1)).mpr ⟨p, pL, by omega, by omega⟩⟩
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨p, pL, heq⟩

public theorem card_starts_le_of_covers {L : List (ℕ × ℕ)} {S : Finset ℕ} (h : Covers L S) :
    (starts S).card ≤ L.length :=
  calc (starts S).card ≤ (L.map Prod.fst).toFinset.card := card_le_card (starts_subset_lefts h)
    _ ≤ (L.map Prod.fst).length := List.toFinset_card_le _
    _ = L.length := List.length_map _

public theorem card_bd_le_of_covers {L : List (ℕ × ℕ)} {S : Finset ℕ} (h : Covers L S) :
    (bd S).card ≤ 2 * L.length := by
  rw [card_bd_eq]
  have := card_starts_le_of_covers h
  omega

public theorem exists_gap (S : Finset ℕ) (s : ℕ) : ∃ e, s ≤ e ∧ e ∉ S := by
  obtain ⟨m, hm⟩ := S.exists_nat_subset_range
  exact ⟨s + m, by omega, fun h => by have := mem_range.mp (hm h); omega⟩

@[expose] public noncomputable def gapAfter (S : Finset ℕ) (s : ℕ) : ℕ :=
  by classical exact Nat.find (exists_gap S s)

public theorem gapAfter_spec (S : Finset ℕ) (s : ℕ) : s ≤ gapAfter S s ∧ gapAfter S s ∉ S := by
  classical
  unfold gapAfter
  convert Nat.find_spec (exists_gap S s)

public theorem mem_of_lt_gapAfter {S : Finset ℕ} {s i : ℕ} (hs : s ≤ i) (hi : i < gapAfter S s) :
    i ∈ S := by
  classical
  unfold gapAfter at hi
  by_contra hn
  have := Nat.find_min (exists_gap S s) (by convert hi)
  exact this ⟨hs, hn⟩

@[expose] public noncomputable def canonicalRuns (S : Finset ℕ) : List (ℕ × ℕ) :=
  (starts S).toList.map (fun s => (s, gapAfter S s))

public theorem canonicalRuns_length (S : Finset ℕ) : (canonicalRuns S).length = (starts S).card := by
  simp [canonicalRuns]

public theorem canonicalRuns_covers (S : Finset ℕ) : Covers (canonicalRuns S) S := by
  classical
  intro i
  constructor
  · intro iS
    have ex : ∃ s, s ≤ i ∧ ∀ j, s ≤ j → j ≤ i → j ∈ S :=
      ⟨i, le_rfl, fun j h1 h2 => by rwa [show j = i by omega]⟩
    obtain ⟨si, sall⟩ := Nat.find_spec ex
    set s := Nat.find ex with hsdef
    have sS : s ∈ S := sall s le_rfl si
    have sp : ¬ PrevIn S s := by
      rintro ⟨pos, mem⟩
      have := Nat.find_min ex (show s - 1 < s by omega)
      apply this
      refine ⟨by omega, fun j h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact mem
      · exact sall j (by omega) h2
    have hstart : s ∈ starts S := mem_starts.mpr ⟨sS, sp⟩
    have hgap : i < gapAfter S s := by
      obtain ⟨g1, g2⟩ := gapAfter_spec S s
      by_contra hle
      exact g2 (sall _ g1 (by omega))
    refine ⟨(s, gapAfter S s), ?_, si, hgap⟩
    unfold canonicalRuns
    rw [List.mem_map]
    exact ⟨s, mem_toList.mpr hstart, rfl⟩
  · rintro ⟨p, pL, h1, h2⟩
    unfold canonicalRuns at pL
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp pL
    exact mem_of_lt_gapAfter h1 h2

public theorem starts_card_isLeast (S : Finset ℕ) :
    IsLeast {k | ∃ L : List (ℕ × ℕ), Covers L S ∧ L.length = k} (starts S).card :=
  ⟨⟨canonicalRuns S, canonicalRuns_covers S, canonicalRuns_length S⟩,
    fun _ ⟨_, hL, hk⟩ => hk ▸ card_starts_le_of_covers hL⟩

public theorem bd_range {m : ℕ} (hm : 0 < m) : bd (range m) = {0, m} := by
  ext i
  simp only [mem_bd, PrevIn, mem_range, mem_insert, mem_singleton]
  omega

#print axioms bd_symmDiff
#print axioms bd_injective
#print axioms bd_flip
#print axioms bd_symmDiff_eq
#print axioms card_bd_le_hamming
#print axioms starts_card_eq_ends_card
#print axioms card_bd_eq
#print axioms card_bd_le_of_covers
#print axioms canonicalRuns_covers
#print axioms starts_card_isLeast
#print axioms bd_range

end ImproveAudit
