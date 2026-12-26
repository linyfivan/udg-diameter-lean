module

public import BeyondImp033S4Audit

namespace BeyondImp035S4

open Finset BeyondNatarajan BeyondImp033 BeyondImp033C BeyondImp033D BeyondImp033S4 BaselineAudit

public theorem card_le_six_subsets_le (k : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter fun S => S.card ≤ 6).card ≤ 7 * (k + 1) ^ 6 := by
  have hsub : ((univ : Finset (Finset (Fin k))).filter fun S => S.card ≤ 6) ⊆
      (range 7).biUnion fun i => (univ : Finset (Fin k)).powersetCard i := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨S.card, by omega, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range 7, ((univ : Finset (Fin k)).powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 7, (k + 1) ^ 6 := by
      refine sum_le_sum fun i hi => ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      have hi' : i ≤ 6 := by simp only [mem_range] at hi; omega
      calc k.choose i ≤ k ^ i := Nat.choose_le_pow _ _
        _ ≤ (k + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ k) i
        _ ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos k) hi'
    _ = 7 * (k + 1) ^ 6 := by simp

public theorem mem_image_insert_of_seven {k : ℕ} (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (H : Finset (Finset (Fin k))) (h : ℕ)
    (cover : ∀ w ∈ F, ∃ A ∈ H, A.card ≤ h ∧ disagreement w ⊆ A)
    (S : Finset (Fin k)) (hSN : NShatters F S) (h7 : S.card = 7) :
    S ∈ (coveredSubsets H h 6 ×ˢ (univ : Finset (Fin k))).image fun p => insert p.2 p.1 := by
  classical
  obtain ⟨-, w, hw, hcount⟩ := simultaneous_disagreement F hA hB S hSN
  have h6 : 6 ≤ (S ∩ disagreement w).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h6
  obtain ⟨A, hAH, hAh, hdA⟩ := cover w hw
  have hTS : T ⊆ S := hTsub.trans inter_subset_left
  have hTA : T ⊆ A := fun i hi => hdA (mem_inter.1 (hTsub hi)).2
  have hsd : (S \ T).card = 1 := by rw [card_sdiff_of_subset hTS]; omega
  obtain ⟨i, hi⟩ := card_eq_one.1 hsd
  refine mem_image.2 ⟨(T, i), mem_product.2 ⟨?_, mem_univ _⟩, ?_⟩
  · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hTcard⟩, A, hAH, hAh, hTA⟩
  · show insert i T = S
    rw [insert_eq, ← hi, union_comm, union_sdiff_of_subset hTS]

public theorem full_s4 {k : ℕ} (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4)
    (cover : ∀ w ∈ F, ∃ A ∈ H, A.card ≤ h ∧ disagreement w ⊆ A) :
    F.card ≤ 7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
      6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
  classical
  have hA0 := card_le_sum_six_pow_nShattered F
  set NS := (univ : Finset (Finset (Fin k))).filter (fun S => NShatters F S) with hNS
  set NL := NS.filter (fun S => ¬ S.card ≤ 6) with hNL
  have memNS : ∀ S ∈ NS, NShatters F S := fun S hS => (mem_filter.1 hS).2

  have small : ∑ S ∈ NS.filter (fun S => S.card ≤ 6), 6 ^ S.card ≤ 7 * 6 ^ 6 * (k + 1) ^ 6 := by
    calc ∑ S ∈ NS.filter (fun S => S.card ≤ 6), 6 ^ S.card
        ≤ ∑ _S ∈ NS.filter (fun S => S.card ≤ 6), 6 ^ 6 :=
          sum_le_sum fun S hS => Nat.pow_le_pow_right (by norm_num) (mem_filter.1 hS).2
      _ = (NS.filter (fun S => S.card ≤ 6)).card * 6 ^ 6 := by rw [sum_const, smul_eq_mul]
      _ ≤ (7 * (k + 1) ^ 6) * 6 ^ 6 := by
          refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (card_le_six_subsets_le k))
          exact filter_subset_filter _ (subset_univ _)
      _ = 7 * 6 ^ 6 * (k + 1) ^ 6 := by ring

  have seven : ∑ S ∈ NL.filter (fun S => S.card = 7), 6 ^ S.card ≤
      6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 := by
    have hsub : NL.filter (fun S => S.card = 7) ⊆
        (coveredSubsets H h 6 ×ˢ (univ : Finset (Fin k))).image fun p => insert p.2 p.1 := by
      intro S hS
      obtain ⟨hSL, h7⟩ := mem_filter.1 hS
      exact mem_image_insert_of_seven F hA hB H h cover S (memNS S (mem_filter.1 hSL).1) h7
    calc ∑ S ∈ NL.filter (fun S => S.card = 7), 6 ^ S.card
        = ∑ _S ∈ NL.filter (fun S => S.card = 7), 6 ^ 7 :=
          sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2]
      _ = (NL.filter (fun S => S.card = 7)).card * 6 ^ 7 := by rw [sum_const, smul_eq_mul]
      _ ≤ ((coveredSubsets H h 6).card * k) * 6 ^ 7 := by
          refine Nat.mul_le_mul_right _ ((card_le_card hsub).trans ?_)
          refine card_image_le.trans ?_
          rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ ((1244160 * (k + 1) ^ 4 * (h + 1) ^ 2) * (k + 1)) * 6 ^ 7 :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (card_coveredSubsets_six_le H h trace) (Nat.le_succ k))
      _ = 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 := by ring

  have big : ∀ S ∈ NL.filter (fun S => ¬ S.card = 7), S ∈ coveredSubsets H h 8 := by
    intro S hS
    obtain ⟨hSL, hS7⟩ := mem_filter.1 hS
    obtain ⟨hSN, hS6⟩ := mem_filter.1 hSL
    obtain ⟨h8, w, hw, hcount⟩ := simultaneous_disagreement F hA hB S (memNS S hSN)
    have hc : S.card = 8 := by omega
    have hsub : S ∩ disagreement w = S :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    obtain ⟨A, hAH, hAh, hdA⟩ := cover w hw
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, A, hAH, hAh, ?_⟩
    intro i hi
    have hi' : i ∈ S ∩ disagreement w := by rw [hsub]; exact hi
    exact hdA (mem_inter.1 hi').2
  have large : ∑ S ∈ NL.filter (fun S => ¬ S.card = 7), 6 ^ S.card ≤
      6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
    calc ∑ S ∈ NL.filter (fun S => ¬ S.card = 7), 6 ^ S.card
        = ∑ _S ∈ NL.filter (fun S => ¬ S.card = 7), 6 ^ 8 := by
          refine sum_congr rfl fun S hS => ?_
          rw [(mem_powersetCard.1 (mem_filter.1 (big S hS)).1).2]
      _ = (NL.filter (fun S => ¬ S.card = 7)).card * 6 ^ 8 := by rw [sum_const, smul_eq_mul]
      _ ≤ (coveredSubsets H h 8).card * 6 ^ 8 :=
          Nat.mul_le_mul_right _ (card_le_card fun S hS => big S hS)
      _ ≤ (4976640 * (k + 1) ^ 4 * (h + 1) ^ 4) * 6 ^ 8 :=
          Nat.mul_le_mul_right _ (card_coveredSubsets_eight_le H h trace)
      _ = 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by ring
  calc F.card ≤ ∑ S ∈ NS, 6 ^ S.card := hA0
    _ = ∑ S ∈ NS.filter (fun S => S.card ≤ 6), 6 ^ S.card + ∑ S ∈ NL, 6 ^ S.card :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ = ∑ S ∈ NS.filter (fun S => S.card ≤ 6), 6 ^ S.card +
          (∑ S ∈ NL.filter (fun S => S.card = 7), 6 ^ S.card +
            ∑ S ∈ NL.filter (fun S => ¬ S.card = 7), 6 ^ S.card) := by
        congr 1
        exact (sum_filter_add_sum_filter_not NL (fun S => S.card = 7) _).symm
    _ ≤ 7 * 6 ^ 6 * (k + 1) ^ 6 + (6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
          6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4) :=
        Nat.add_le_add small (Nat.add_le_add seven large)
    _ = _ := by ring

public theorem full_s4_const {k : ℕ} (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4)
    (cover : ∀ w ∈ F, ∃ A ∈ H, A.card ≤ h ∧ disagreement w ⊆ A) :
    F.card ≤ 6 ^ 8 * 4976640 *
      ((k + 1) ^ 6 + (k + 1) ^ 5 * (h + 1) ^ 2 + (k + 1) ^ 4 * (h + 1) ^ 4) := by
  have := full_s4 F hA hB H h trace cover
  have e1 : 7 * 6 ^ 6 * (k + 1) ^ 6 ≤ 6 ^ 8 * 4976640 * (k + 1) ^ 6 :=
    Nat.mul_le_mul_right _ (by norm_num)
  have e2 : 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 ≤
      6 ^ 8 * 4976640 * (k + 1) ^ 5 * (h + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  calc F.card ≤ _ := this
    _ ≤ 6 ^ 8 * 4976640 * (k + 1) ^ 6 + 6 ^ 8 * 4976640 * (k + 1) ^ 5 * (h + 1) ^ 2 +
          6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 :=
        Nat.add_le_add_right (Nat.add_le_add e1 e2) _
    _ = _ := by ring

public theorem udg_lightWords_card_le_full {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V) (columns : Finset V) (h : ℕ) :
    ((columns.filter fun x => (shellSample (thresholdGraph point 1) c r x).card ≤ h).image
        (auxWord (thresholdGraph point 1) M₁ M₂ r c)).card ≤
      7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
        6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
  set G := thresholdGraph point 1
  have dim := unitThreshold_lastTickDimensionFour point
  refine full_s4 _ (auxWord_projA_vc G dim M₁ M₂ r c _) (auxWord_projB_vc G dim M₁ M₂ r c _)
    (columns.image fun x => shellSample G c r x) h (shellSample_traces_card_le point c r columns)
    ?_
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
  exact ⟨shellSample G c r x, mem_image_of_mem _ (mem_filter.1 hx).1, (mem_filter.1 hx).2,
    disagreement_auxWord_subset G M₁ M₂ r c x⟩

public theorem udg_words_card_le_full {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V) (columns : Finset V) (h : ℕ) :
    (columns.image (auxWord (thresholdGraph point 1) M₁ M₂ r c)).card ≤
      7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
        6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 +
        (columns.filter fun x => ¬ (shellSample (thresholdGraph point 1) c r x).card ≤ h).card := by
  set G := thresholdGraph point 1
  set p : V → Prop := fun x => (shellSample G c r x).card ≤ h
  have split := filter_union_filter_not_eq (p := p) columns
  calc (columns.image (auxWord G M₁ M₂ r c)).card
      = ((columns.filter p ∪ columns.filter fun x => ¬ p x).image (auxWord G M₁ M₂ r c)).card := by
        rw [split]
    _ ≤ ((columns.filter p).image (auxWord G M₁ M₂ r c)).card +
          ((columns.filter fun x => ¬ p x).image (auxWord G M₁ M₂ r c)).card := by
        rw [image_union]
        exact card_union_le _ _
    _ ≤ _ := Nat.add_le_add (udg_lightWords_card_le_full point M₁ M₂ r c columns h) card_image_le

public theorem sum_udg_words_le_full {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) {k m : ℕ} (c : Fin k → V) (ρ : Fin m → ℤ) (hρ : Function.Injective ρ)
    (columns : Finset V) (h : ℕ) :
    (h + 1) * ∑ j, (columns.image (auxWord (thresholdGraph point 1) M₁ M₂ (ρ j) c)).card ≤
      (h + 1) * m * (7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
        6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4) + 2 * k * columns.card := by
  set G := thresholdGraph point 1
  set B := 7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (h + 1) ^ 2 +
    6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4
  have each : ∀ j, (columns.image (auxWord G M₁ M₂ (ρ j) c)).card ≤
      B + (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card :=
    fun j => udg_words_card_le_full point M₁ M₂ (ρ j) c columns h
  have heavy := sum_heavy_le G c ρ hρ columns h
  calc (h + 1) * ∑ j, (columns.image (auxWord G M₁ M₂ (ρ j) c)).card
      ≤ (h + 1) * ∑ j, (B + (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j _ => each j)
    _ = (h + 1) * m * B +
          (h + 1) * ∑ j, (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ _ := Nat.add_le_add_left heavy _

end BeyondImp035S4

#print axioms BeyondImp035S4.card_le_six_subsets_le
#print axioms BeyondImp035S4.mem_image_insert_of_seven
#print axioms BeyondImp035S4.full_s4
#print axioms BeyondImp035S4.full_s4_const
#print axioms BeyondImp035S4.udg_lightWords_card_le_full
#print axioms BeyondImp035S4.udg_words_card_le_full
#print axioms BeyondImp035S4.sum_udg_words_le_full
