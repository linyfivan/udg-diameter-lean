module

public import Mathlib

namespace BeyondNatarajan

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

@[expose] public def NShatters {K : ℕ} (F : Finset (Fin K → α)) (S : Finset (Fin K)) : Prop :=
  ∃ f g : Fin K → α, (∀ i ∈ S, f i ≠ g i) ∧
    ∀ t : Fin K → Bool, ∃ w ∈ F, ∀ i ∈ S, w i = if t i then f i else g i

@[expose] public def natPhi (P K d : ℕ) : ℕ := ∑ i ∈ range d, K.choose i * P ^ i

theorem natPhi_succ_succ (P K d : ℕ) :
    natPhi P (K + 1) (d + 1) = natPhi P K (d + 1) + P * natPhi P K d := by
  unfold natPhi
  rw [sum_range_succ', sum_range_succ' (fun i => K.choose i * P ^ i), mul_sum]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, pow_zero, add_mul, sum_add_distrib]
  have : ∀ i ∈ range d, K.choose i * P ^ (i + 1) = P * (K.choose i * P ^ i) := by
    intro i _; ring
  rw [sum_congr rfl this]
  ring

omit [DecidableEq α] [Fintype α] in

public theorem nShatters_empty {K : ℕ} {F : Finset (Fin K → α)} {w : Fin K → α} (hw : w ∈ F) :
    NShatters F ∅ :=
  ⟨w, w, by simp, fun _ => ⟨w, hw, by simp⟩⟩

def ext {K : ℕ} (F : Finset (Fin (K + 1) → α)) (w' : Fin K → α) : Finset α :=
  univ.filter fun a => Fin.snoc (α := fun _ => α) w' a ∈ F

theorem card_eq_sum_ext {K : ℕ} (F : Finset (Fin (K + 1) → α)) :
    F.card = ∑ w' ∈ F.image Fin.init, (ext F w').card := by
  have hbij : F.card = ((F.image Fin.init ×ˢ (univ : Finset α)).filter
      fun p => Fin.snoc (α := fun _ => α) p.1 p.2 ∈ F).card := by
    refine card_bij' (fun x _ => (Fin.init x, x (Fin.last K)))
      (fun p _ => Fin.snoc (α := fun _ => α) p.1 p.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_product, mem_image, mem_univ, and_true]
      exact ⟨⟨x, hx, rfl⟩, by simpa [Fin.snoc_init_self] using hx⟩
    · intro p hp
      exact (mem_filter.1 hp).2
    · intro x _
      simp [Fin.snoc_init_self]
    · intro p _
      simp [Fin.init_snoc, Fin.snoc_last]
  rw [hbij, card_filter, sum_product]
  refine sum_congr rfl fun w' _ => ?_
  rw [ext, card_filter]

public def pairPrefixes {K : ℕ} (F : Finset (Fin (K + 1) → α)) (P : Finset α) : Finset (Fin K → α) :=
  (F.image Fin.init).filter fun w' => P ⊆ ext F w'

public def letterPairs (α : Type*) [DecidableEq α] [Fintype α] : Finset (Finset α) :=
  (univ : Finset α).powersetCard 2

public theorem card_letterPairs : (letterPairs α).card = (Fintype.card α).choose 2 := by
  simp [letterPairs, card_powersetCard]

theorem le_one_add_choose_two (e : ℕ) : e ≤ 1 + e.choose 2 := by
  cases e with
  | zero => simp
  | succ e =>
    show e + 1 ≤ 1 + (e + 1).choose (1 + 1)
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

public theorem card_le_init_add_pairs {K : ℕ} (F : Finset (Fin (K + 1) → α)) :
    F.card ≤ (F.image Fin.init).card +
      ∑ P ∈ letterPairs α, (pairPrefixes F P).card := by
  rw [card_eq_sum_ext]
  have hpair : ∀ w' : Fin K → α, ((ext F w').card).choose 2 =
      ((letterPairs α).filter fun P => P ⊆ ext F w').card := by
    intro w'
    rw [← card_powersetCard]
    congr 1
    ext P
    simp [letterPairs, mem_powersetCard, and_comm]
  calc ∑ w' ∈ F.image Fin.init, (ext F w').card
      ≤ ∑ w' ∈ F.image Fin.init, (1 + ((ext F w').card).choose 2) := by
        refine sum_le_sum fun w' _ => ?_
        exact le_one_add_choose_two _
    _ = (F.image Fin.init).card + ∑ P ∈ letterPairs α, (pairPrefixes F P).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        congr 1
        rw [sum_congr rfl fun w' _ => hpair w']
        simp only [card_filter, pairPrefixes]
        exact sum_comm

omit [Fintype α] in

public theorem nShatters_of_init {K : ℕ} {F : Finset (Fin (K + 1) → α)} {S : Finset (Fin K)}
    (h : NShatters (F.image Fin.init) S) : NShatters F (S.map Fin.castSuccEmb) := by
  obtain ⟨f, g, hfg, hmix⟩ := h
  obtain ⟨w0, hw0, -⟩ := hmix (fun _ => true)
  obtain ⟨x0, -, -⟩ := mem_image.1 hw0
  let a := x0 (Fin.last K)
  refine ⟨Fin.snoc (α := fun _ => α) f a, Fin.snoc (α := fun _ => α) g a, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    simpa [Fin.snoc_castSucc] using hfg j hj
  · intro t
    obtain ⟨w', hw', hwt⟩ := hmix (fun j => t (Fin.castSucc j))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw'
    refine ⟨x, hx, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    have := hwt j hj
    simp only [Fin.init] at this
    simpa [Fin.snoc_castSucc] using this

public theorem nShatters_of_pair {K : ℕ} {F : Finset (Fin (K + 1) → α)} {S : Finset (Fin K)}
    {P : Finset α} (hP : P ∈ letterPairs α) (h : NShatters (pairPrefixes F P) S) :
    NShatters F (insert (Fin.last K) (S.map Fin.castSuccEmb)) := by
  obtain ⟨f, g, hfg, hmix⟩ := h
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
  refine ⟨Fin.snoc (α := fun _ => α) f a, Fin.snoc (α := fun _ => α) g b, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · simpa using hab
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      simpa [Fin.snoc_castSucc] using hfg j hj
  · intro t
    obtain ⟨w', hw', hwt⟩ := hmix (fun j => t (Fin.castSucc j))
    have hsub : ({a, b} : Finset α) ⊆ ext F w' := (mem_filter.1 hw').2
    let c := if t (Fin.last K) then a else b
    have hc : Fin.snoc (α := fun _ => α) w' c ∈ F := by
      have : c ∈ ({a, b} : Finset α) := by
        by_cases ht : t (Fin.last K) <;> simp [c, ht]
      exact (mem_filter.1 (hsub this)).2
    refine ⟨_, hc, fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · by_cases ht : t (Fin.last K) <;> simp [c, ht]
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      simpa [Fin.snoc_castSucc] using hwt j hj

public theorem last_not_mem_map {K : ℕ} (S : Finset (Fin K)) :
    Fin.last K ∉ S.map Fin.castSuccEmb := by
  intro h
  obtain ⟨j, -, hj⟩ := mem_map.1 h
  exact Fin.castSucc_ne_last j hj

public theorem card_le_natPhi : ∀ (K d : ℕ) (F : Finset (Fin K → α)),
    (∀ S, NShatters F S → S.card < d) →
      F.card ≤ natPhi ((Fintype.card α).choose 2) K d := by
  intro K
  induction K with
  | zero =>
    intro d F hdim
    rcases d with _ | d
    · rcases F.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
      · simp
      · exact absurd (hdim ∅ (nShatters_empty hw)) (by simp)
    · calc F.card ≤ (univ : Finset (Fin 0 → α)).card := card_le_univ F
        _ = 1 := by simp
        _ ≤ natPhi _ 0 (d + 1) := by
          unfold natPhi
          rw [sum_range_succ']
          simp
  | succ K ih =>
    intro d F hdim
    rcases d with _ | d
    · rcases F.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
      · simp
      · exact absurd (hdim ∅ (nShatters_empty hw)) (by simp)
    · have hinit : (F.image Fin.init).card ≤ natPhi ((Fintype.card α).choose 2) K (d + 1) :=
        ih (d + 1) _ fun S hS => by
          have := hdim _ (nShatters_of_init hS)
          simpa using this
      have hpairs : ∀ P ∈ letterPairs α,
          (pairPrefixes F P).card ≤ natPhi ((Fintype.card α).choose 2) K d := by
        intro P hP
        refine ih d _ fun S hS => ?_
        have := hdim _ (nShatters_of_pair hP hS)
        rw [card_insert_of_notMem (last_not_mem_map S), card_map] at this
        omega
      calc F.card ≤ (F.image Fin.init).card + ∑ P ∈ letterPairs α, (pairPrefixes F P).card :=
            card_le_init_add_pairs F
        _ ≤ natPhi _ K (d + 1) + ∑ _P ∈ letterPairs α, natPhi ((Fintype.card α).choose 2) K d :=
            Nat.add_le_add hinit (sum_le_sum hpairs)
        _ = natPhi _ (K + 1) (d + 1) := by
            rw [sum_const, card_letterPairs, smul_eq_mul, natPhi_succ_succ]

public theorem card_le_of_natarajanDim_le {K d : ℕ} (F : Finset (Fin K → α))
    (hdim : ∀ S, NShatters F S → S.card ≤ d) :
    F.card ≤ ∑ i ∈ range (d + 1), K.choose i * ((Fintype.card α).choose 2) ^ i :=
  card_le_natPhi K (d + 1) F fun S hS => Nat.lt_succ_of_le (hdim S hS)

public theorem card_le_of_natarajanDim_le_four_letters {K d : ℕ}
    (F : Finset (Fin K → Bool × Bool)) (hdim : ∀ S, NShatters F S → S.card ≤ d) :
    F.card ≤ ∑ i ∈ range (d + 1), K.choose i * 6 ^ i := by
  have h := card_le_of_natarajanDim_le F hdim
  simpa [show Nat.choose 4 2 = 6 from rfl] using h

end BeyondNatarajan

#print axioms BeyondNatarajan.card_le_natPhi
#print axioms BeyondNatarajan.card_le_of_natarajanDim_le_four_letters
