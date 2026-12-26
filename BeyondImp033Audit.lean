module

public import BeyondNatarajanAudit

namespace BeyondImp033

open Finset BeyondNatarajan

section TaskA

variable {α : Type*} [DecidableEq α] [Fintype α]

open Classical in

public theorem card_le_sum_pow_nShattered : ∀ {K : ℕ} (F : Finset (Fin K → α)),
    F.card ≤ ∑ S ∈ univ.filter (fun S => NShatters F S), ((Fintype.card α).choose 2) ^ S.card := by
  intro K
  induction K with
  | zero =>
    intro F
    rcases F.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    · have h1 : F.card ≤ 1 := by
        calc F.card ≤ (univ : Finset (Fin 0 → α)).card := card_le_univ F
          _ = 1 := by simp
      have hmem : (∅ : Finset (Fin 0)) ∈ univ.filter (fun S => NShatters F S) :=
        mem_filter.2 ⟨mem_univ _, nShatters_empty hw⟩
      calc F.card ≤ 1 := h1
        _ = ((Fintype.card α).choose 2) ^ (∅ : Finset (Fin 0)).card := by simp
        _ ≤ _ := single_le_sum (f := fun S : Finset (Fin 0) => ((Fintype.card α).choose 2) ^ S.card)
            (fun _ _ => Nat.zero_le _) hmem
  | succ K ih =>
    intro F
    let P := (Fintype.card α).choose 2
    let NF := univ.filter (fun S : Finset (Fin (K + 1)) => NShatters F S)
    let N0 := univ.filter (fun S : Finset (Fin K) => NShatters (F.image Fin.init) S)
    let A := univ.filter
      (fun T : Finset (Fin K) => ∃ Q ∈ letterPairs α, NShatters (pairPrefixes F Q) T)
    let l1 : Finset (Fin K) → Finset (Fin (K + 1)) := fun T => T.map Fin.castSuccEmb
    let l2 : Finset (Fin K) → Finset (Fin (K + 1)) :=
      fun T => insert (Fin.last K) (T.map Fin.castSuccEmb)
    have hl1 : Set.InjOn l1 N0 := fun T _ T' _ h => map_inj.1 h
    have hl2 : Set.InjOn l2 A := by
      intro T _ T' _ h
      ext j
      have := congrArg (fun X => Fin.castSucc j ∈ X) h
      simpa [l2, Fin.castSucc_ne_last] using this
    have hdisj : Disjoint (N0.image l1) (A.image l2) := by
      rw [disjoint_left]
      intro X h1 h2
      obtain ⟨T, -, rfl⟩ := mem_image.1 h1
      obtain ⟨T', -, hT'⟩ := mem_image.1 h2
      have : Fin.last K ∈ l2 T' := mem_insert_self _ _
      rw [hT'] at this
      exact last_not_mem_map T this
    have hsub : N0.image l1 ∪ A.image l2 ⊆ NF := by
      intro X hX
      rcases mem_union.1 hX with h | h
      · obtain ⟨T, hT, rfl⟩ := mem_image.1 h
        exact mem_filter.2 ⟨mem_univ _, nShatters_of_init (mem_filter.1 hT).2⟩
      · obtain ⟨T, hT, rfl⟩ := mem_image.1 h
        obtain ⟨Q, hQ, hs⟩ := (mem_filter.1 hT).2
        exact mem_filter.2 ⟨mem_univ _, nShatters_of_pair hQ hs⟩
    have hpairs : ∀ Q ∈ letterPairs α, (pairPrefixes F Q).card ≤ ∑ T ∈ A, P ^ T.card := by
      intro Q hQ
      calc (pairPrefixes F Q).card
          ≤ ∑ T ∈ univ.filter (fun T => NShatters (pairPrefixes F Q) T), P ^ T.card := ih _
        _ ≤ ∑ T ∈ A, P ^ T.card := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro T hT
          exact mem_filter.2 ⟨mem_univ _, Q, hQ, (mem_filter.1 hT).2⟩
    calc F.card ≤ (F.image Fin.init).card + ∑ Q ∈ letterPairs α, (pairPrefixes F Q).card :=
          card_le_init_add_pairs F
      _ ≤ ∑ T ∈ N0, P ^ T.card + ∑ _Q ∈ letterPairs α, ∑ T ∈ A, P ^ T.card :=
          Nat.add_le_add (ih _) (sum_le_sum hpairs)
      _ = ∑ X ∈ N0.image l1, P ^ X.card + ∑ X ∈ A.image l2, P ^ X.card := by
          rw [sum_image hl1, sum_image hl2, sum_const, card_letterPairs, smul_eq_mul, mul_sum]
          congr 1
          · refine sum_congr rfl fun T _ => ?_
            simp [l1]
          · refine sum_congr rfl fun T _ => ?_
            simp only [l2]
            rw [card_insert_of_notMem (last_not_mem_map T), card_map, pow_succ, mul_comm]
      _ = ∑ X ∈ N0.image l1 ∪ A.image l2, P ^ X.card := (sum_union hdisj).symm
      _ ≤ ∑ X ∈ NF, P ^ X.card :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end TaskA

open Classical in

public theorem card_le_sum_six_pow_nShattered {K : ℕ} (F : Finset (Fin K → Bool × Bool)) :
    F.card ≤ ∑ S ∈ univ.filter (fun S => NShatters F S), 6 ^ S.card := by
  have h := card_le_sum_pow_nShattered F
  simpa [show Nat.choose 4 2 = 6 from rfl] using h

section TaskB

variable {k : ℕ}

@[expose] public def BShatters (G : Finset (Fin k → Bool)) (S : Finset (Fin k)) : Prop :=
  ∀ p : Fin k → Bool, ∃ g ∈ G, ∀ i ∈ S, g i = p i

@[expose] public def projA (F : Finset (Fin k → Bool × Bool)) : Finset (Fin k → Bool) :=
  F.image fun w i => (w i).1

@[expose] public def projB (F : Finset (Fin k → Bool × Bool)) : Finset (Fin k → Bool) :=
  F.image fun w i => (w i).2

@[expose] public def disagreement (w : Fin k → Bool × Bool) : Finset (Fin k) :=
  univ.filter fun i => (w i).1 ≠ (w i).2

theorem pointwise_two_le : ∀ x y : Bool × Bool, x ≠ y →
    2 ≤ (if x.1 ≠ y.1 then 1 else 0) + (if x.2 ≠ y.2 then 1 else 0) +
      (if (if decide (x.1 ≠ x.2) then x else y).1 ≠ (if decide (x.1 ≠ x.2) then x else y).2
        then 1 else 0) := by
  decide

theorem pointwise_one_le : ∀ x y : Bool × Bool, x ≠ y →
    1 ≤ (if x.1 ≠ y.1 then 1 else 0) + (if x.2 ≠ y.2 then 1 else 0) := by
  decide

theorem bShatters_of_nShatters (F : Finset (Fin k → Bool × Bool)) (S : Finset (Fin k))
    (f g : Fin k → Bool × Bool)
    (hmix : ∀ t : Fin k → Bool, ∃ w ∈ F, ∀ i ∈ S, w i = if t i then f i else g i)
    (π : Bool × Bool → Bool) :
    BShatters (F.image fun w i => π (w i)) (S.filter fun i => π (f i) ≠ π (g i)) := by
  intro p
  obtain ⟨w, hw, hwt⟩ := hmix fun i => decide (p i = π (f i))
  refine ⟨fun i => π (w i), mem_image.2 ⟨w, hw, rfl⟩, fun i hi => ?_⟩
  obtain ⟨hiS, hne⟩ := mem_filter.1 hi
  show π (w i) = p i
  rw [hwt i hiS]
  by_cases h : p i = π (f i)
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    revert h hne
    cases p i <;> cases π (f i) <;> cases π (g i) <;> simp

public theorem simultaneous_disagreement (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (S : Finset (Fin k)) (hS : NShatters F S) :
    S.card ≤ 8 ∧ ∃ w ∈ F, 2 * S.card ≤ 8 + (S ∩ disagreement w).card := by
  obtain ⟨f, g, hfg, hmix⟩ := hS
  have hDA := hA _ (bShatters_of_nShatters F S f g hmix Prod.fst)
  have hDB := hB _ (bShatters_of_nShatters F S f g hmix Prod.snd)
  rw [card_filter] at hDA hDB
  refine ⟨?_, ?_⟩
  · have : S.card ≤ ∑ i ∈ S, ((if (f i).1 ≠ (g i).1 then 1 else 0) +
        (if (f i).2 ≠ (g i).2 then 1 else 0)) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun i hi => pointwise_one_le (f i) (g i) (hfg i hi)
    rw [sum_add_distrib] at this
    omega
  · obtain ⟨w, hw, hwt⟩ := hmix fun i => decide ((f i).1 ≠ (f i).2)
    refine ⟨w, hw, ?_⟩
    have hinter : S ∩ disagreement w = S.filter fun i => (w i).1 ≠ (w i).2 := by
      ext i
      simp [disagreement]
    have : 2 * S.card ≤ ∑ i ∈ S, ((if (f i).1 ≠ (g i).1 then 1 else 0) +
        (if (f i).2 ≠ (g i).2 then 1 else 0) + (if (w i).1 ≠ (w i).2 then 1 else 0)) := by
      rw [card_eq_sum_ones, mul_sum, mul_one]
      refine sum_le_sum fun i hi => ?_
      rw [hwt i hi]
      exact pointwise_two_le (f i) (g i) (hfg i hi)
    rw [sum_add_distrib, sum_add_distrib] at this
    rw [hinter, card_filter]
    omega

end TaskB

end BeyondImp033

#print axioms BeyondImp033.card_le_sum_pow_nShattered
#print axioms BeyondImp033.card_le_sum_six_pow_nShattered
#print axioms BeyondImp033.simultaneous_disagreement
