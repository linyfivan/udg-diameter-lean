module

public import BeyondImp033Audit
public import BeyondImp033CAudit
public import BeyondImp033DAudit

namespace BeyondImp033S4

open Finset BeyondNatarajan BeyondImp033 BeyondImp033C BeyondImp033D BaselineAudit

public theorem card_small_subsets_le (k : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter fun S => S.card ≤ 7).card ≤ 8 * (k + 1) ^ 7 := by
  have hsub : ((univ : Finset (Finset (Fin k))).filter fun S => S.card ≤ 7) ⊆
      (range 8).biUnion fun i => (univ : Finset (Fin k)).powersetCard i := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨S.card, by omega, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ range 8, ((univ : Finset (Fin k)).powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 8, (k + 1) ^ 7 := by
      refine sum_le_sum fun i hi => ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      have hi' : i ≤ 7 := by simp only [mem_range] at hi; omega
      calc k.choose i ≤ k ^ i := Nat.choose_le_pow _ _
        _ ≤ (k + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ k) i
        _ ≤ (k + 1) ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos k) hi'
    _ = 8 * (k + 1) ^ 7 := by simp

public theorem weak_s4 {k : ℕ} (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4)
    (cover : ∀ w ∈ F, ∃ A ∈ H, A.card ≤ h ∧ disagreement w ⊆ A) :
    F.card ≤ 8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
  classical
  have hA0 := card_le_sum_six_pow_nShattered F
  set NS := (univ : Finset (Finset (Fin k))).filter (fun S => NShatters F S) with hNS

  have big : ∀ S ∈ NS.filter (fun S => ¬ S.card ≤ 7), S ∈ coveredSubsets H h 8 := by
    intro S hS
    obtain ⟨hSN, hS7⟩ := mem_filter.1 hS
    have hSN' : NShatters F S := (mem_filter.1 hSN).2
    obtain ⟨h8, w, hw, hcount⟩ := simultaneous_disagreement F hA hB S hSN'
    have hc : S.card = 8 := by omega
    have hsub : S ∩ disagreement w = S :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    obtain ⟨A, hAH, hAh, hdA⟩ := cover w hw
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, A, hAH, hAh, ?_⟩
    intro i hi
    have hi' : i ∈ S ∩ disagreement w := by rw [hsub]; exact hi
    exact hdA (mem_inter.1 hi').2
  have small : ∑ S ∈ NS.filter (fun S => S.card ≤ 7), 6 ^ S.card ≤
      8 * 6 ^ 7 * (k + 1) ^ 7 := by
    calc ∑ S ∈ NS.filter (fun S => S.card ≤ 7), 6 ^ S.card
        ≤ ∑ _S ∈ NS.filter (fun S => S.card ≤ 7), 6 ^ 7 :=
          sum_le_sum fun S hS => Nat.pow_le_pow_right (by norm_num) (mem_filter.1 hS).2
      _ = (NS.filter (fun S => S.card ≤ 7)).card * 6 ^ 7 := by rw [sum_const, smul_eq_mul]
      _ ≤ (8 * (k + 1) ^ 7) * 6 ^ 7 := by
          refine Nat.mul_le_mul_right _ ((card_le_card ?_).trans (card_small_subsets_le k))
          exact filter_subset_filter _ (subset_univ _)
      _ = 8 * 6 ^ 7 * (k + 1) ^ 7 := by ring
  have large : ∑ S ∈ NS.filter (fun S => ¬ S.card ≤ 7), 6 ^ S.card ≤
      6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
    calc ∑ S ∈ NS.filter (fun S => ¬ S.card ≤ 7), 6 ^ S.card
        = ∑ _S ∈ NS.filter (fun S => ¬ S.card ≤ 7), 6 ^ 8 := by
          refine sum_congr rfl fun S hS => ?_
          rw [(mem_powersetCard.1 (mem_filter.1 (big S hS)).1).2]
      _ = (NS.filter (fun S => ¬ S.card ≤ 7)).card * 6 ^ 8 := by rw [sum_const, smul_eq_mul]
      _ ≤ (coveredSubsets H h 8).card * 6 ^ 8 :=
          Nat.mul_le_mul_right _ (card_le_card fun S hS => big S hS)
      _ ≤ (4976640 * (k + 1) ^ 4 * (h + 1) ^ 4) * 6 ^ 8 :=
          Nat.mul_le_mul_right _ (card_coveredSubsets_eight_le H h trace)
      _ = 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by ring
  calc F.card ≤ ∑ S ∈ NS, 6 ^ S.card := hA0
    _ = ∑ S ∈ NS.filter (fun S => S.card ≤ 7), 6 ^ S.card +
          ∑ S ∈ NS.filter (fun S => ¬ S.card ≤ 7), 6 ^ S.card :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := Nat.add_le_add small large

public theorem weak_s4_const {k : ℕ} (F : Finset (Fin k → Bool × Bool))
    (hA : ∀ S, BShatters (projA F) S → S.card ≤ 4)
    (hB : ∀ S, BShatters (projB F) S → S.card ≤ 4)
    (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4)
    (cover : ∀ w ∈ F, ∃ A ∈ H, A.card ≤ h ∧ disagreement w ⊆ A) :
    F.card ≤ 6 ^ 8 * 4976640 * ((k + 1) ^ 7 + (k + 1) ^ 4 * (h + 1) ^ 4) := by
  have := weak_s4 F hA hB H h trace cover
  have e : 8 * 6 ^ 7 * (k + 1) ^ 7 ≤ 6 ^ 8 * 4976640 * (k + 1) ^ 7 :=
    Nat.mul_le_mul_right _ (by norm_num)
  calc F.card ≤ _ := this
    _ ≤ 6 ^ 8 * 4976640 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 :=
        Nat.add_le_add_right e _
    _ = _ := by ring

public theorem bShatters_masked_typedBall_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (dim : LastTickDimensionFour G) (M : Set V) (r : ℤ) {k : ℕ}
    (c : Fin k → V) (mask : Fin k → Prop) (columns : Finset V) (f : V → Fin k → Bool)
    (hf : ∀ x i, f x i = true ↔ mask i ∧ x ∈ signedTypedBall G M r (c i))
    (S : Finset (Fin k)) (hS : BShatters (columns.image f) S) : S.card ≤ 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp

  have hon : ∀ i ∈ S, mask i := by
    intro i hi
    obtain ⟨g, hg, hgS⟩ := hS fun _ => true
    obtain ⟨x, -, rfl⟩ := mem_image.1 hg
    exact ((hf x i).1 (hgS i hi)).1
  have hr : 0 < r := by
    obtain ⟨g, hg, hgS⟩ := hS fun _ => true
    obtain ⟨x, -, rfl⟩ := mem_image.1 hg
    exact ((hf x i₀).1 (hgS i₀ hi₀)).2.1

  have hinj : Set.InjOn c S := by
    intro i hi j hj hcij
    by_contra hne
    obtain ⟨g, hg, hgS⟩ := hS fun l => decide (l = i)
    obtain ⟨x, -, rfl⟩ := mem_image.1 hg
    have h1 : f x i = true := by simpa using hgS i hi
    have h2 : f x j = false := by
      have := hgS j hj
      simp only [show ¬ j = i from fun e => hne e.symm, decide_false] at this
      exact this
    have hx := ((hf x i).1 h1).2
    have h3 : f x j = true := (hf x j).2 ⟨hon j hj, hcij ▸ hx⟩
    rw [h2] at h3
    exact Bool.false_ne_true h3
  have hRcard : (S.image c).card = S.card := card_image_of_injOn hinj
  have hshat : (dualTraces columns (S.image c) (lastTickBit G M (r - 1).toNat)).Shatters
      (S.image c) := by
    intro t ht
    obtain ⟨g, hg, hgS⟩ := hS fun i => decide (c i ∈ t)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    refine ⟨(S.image c).filter fun v => lastTickBit G M (r - 1).toNat v x = true,
      mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
    ext v
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨hvR, -, hbit⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hvR
      rw [← signedTypedBallBit_eq_lastTickBit G M hr] at hbit
      have hmem : f x i = true := (hf x i).2 ⟨hon i hi, of_decide_eq_true hbit⟩
      rw [hgS i hi] at hmem
      exact of_decide_eq_true hmem
    · intro hvt
      have hvR := ht hvt
      refine ⟨hvR, hvR, ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hvR
      rw [← signedTypedBallBit_eq_lastTickBit G M hr]
      have hfi : f x i = true := by rw [hgS i hi]; exact decide_eq_true hvt
      exact decide_eq_true ((hf x i).1 hfi).2
  have := dim M (r - 1).toNat columns (S.image c) hshat
  omega

open Classical in

@[expose] public noncomputable def auxWord {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V)
    (r : ℤ) {k : ℕ} (c : Fin k → V) (x : V) : Fin k → Bool × Bool :=
  fun i => if Live G M₁ (c i) ∧ Live G M₂ (c i) then
    (decide (x ∈ signedTypedBall G M₁ r (c i)), decide (x ∈ signedTypedBall G M₂ r (c i)))
  else (false, false)

@[expose] public noncomputable def auxRoundWord {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (t : ℕ) {k : ℕ} (c : Fin k → V) (x : V) : Fin k → Bool × Bool :=
  auxWord G {v | kind v < t - 1} {v | kind v + 1 = t} r c x

open Classical in

public theorem auxRoundWord_eq {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ) (t : ℕ)
    {k : ℕ} (c : Fin k → V) (x : V) (i : Fin k) :
    auxRoundWord G kind r t c x i =
      if Live G {v | kind v < t - 1} (c i) ∧ Live G {v | kind v + 1 = t} (c i) then
        (decide (x ∈ roundBallRow G kind r (.cumulative (t - 1)) (c i)),
          decide (x ∈ roundBallRow G kind r (.typed t) (c i)))
      else (false, false) := rfl

public theorem auxWord_fst_eq_true {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    {k : ℕ} (c : Fin k → V) (x : V) (i : Fin k) :
    (auxWord G M₁ M₂ r c x i).1 = true ↔
      (Live G M₁ (c i) ∧ Live G M₂ (c i)) ∧ x ∈ signedTypedBall G M₁ r (c i) := by
  unfold auxWord
  split_ifs with hl <;> simp [hl]

public theorem auxWord_snd_eq_true {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    {k : ℕ} (c : Fin k → V) (x : V) (i : Fin k) :
    (auxWord G M₁ M₂ r c x i).2 = true ↔
      (Live G M₁ (c i) ∧ Live G M₂ (c i)) ∧ x ∈ signedTypedBall G M₂ r (c i) := by
  unfold auxWord
  split_ifs with hl <;> simp [hl]

public theorem auxWord_projA_vc {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (dim : LastTickDimensionFour G) (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V)
    (columns : Finset V) :
    ∀ S, BShatters (projA (columns.image (auxWord G M₁ M₂ r c))) S → S.card ≤ 4 := by
  intro S hS
  have e : projA (columns.image (auxWord G M₁ M₂ r c)) =
      columns.image (fun x i => (auxWord G M₁ M₂ r c x i).1) := by
    unfold projA
    rw [image_image]
    rfl
  rw [e] at hS
  exact bShatters_masked_typedBall_card_le G dim M₁ r c _ columns _
    (fun x i => auxWord_fst_eq_true G M₁ M₂ r c x i) S hS

public theorem auxWord_projB_vc {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (dim : LastTickDimensionFour G) (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V)
    (columns : Finset V) :
    ∀ S, BShatters (projB (columns.image (auxWord G M₁ M₂ r c))) S → S.card ≤ 4 := by
  intro S hS
  have e : projB (columns.image (auxWord G M₁ M₂ r c)) =
      columns.image (fun x i => (auxWord G M₁ M₂ r c x i).2) := by
    unfold projB
    rw [image_image]
    rfl
  rw [e] at hS
  exact bShatters_masked_typedBall_card_le G dim M₂ r c _ columns _
    (fun x i => auxWord_snd_eq_true G M₁ M₂ r c x i) S hS

public theorem disagreement_auxWord_subset {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V)
    (r : ℤ) {k : ℕ} (c : Fin k → V) (x : V) :
    disagreement (auxWord G M₁ M₂ r c x) ⊆ shellSample G c r x := by
  classical
  intro i hi
  simp only [disagreement, mem_filter, mem_univ, true_and] at hi
  simp only [shellSample, mem_filter, mem_univ, true_and]
  by_cases hl : Live G M₁ (c i) ∧ Live G M₂ (c i)
  · refine mem_shell_of_disagree G M₁ M₂ r (c i) x hl.1 hl.2 ?_
    have h1 := auxWord_fst_eq_true G M₁ M₂ r c x i
    have h2 := auxWord_snd_eq_true G M₁ M₂ r c x i
    revert hi h1 h2
    cases (auxWord G M₁ M₂ r c x i).1 <;> cases (auxWord G M₁ M₂ r c x i).2 <;>
      simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false,
        not_false_eq_true, false_iff, true_iff, IsEmpty.forall_iff, forall_const] <;>
      intro h1 h2 <;> tauto
  · exfalso
    apply hi
    unfold auxWord
    simp [hl]

public theorem udg_lightWords_card_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V) (columns : Finset V) (h : ℕ) :
    ((columns.filter fun x => (shellSample (thresholdGraph point 1) c r x).card ≤ h).image
        (auxWord (thresholdGraph point 1) M₁ M₂ r c)).card ≤
      8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
  set G := thresholdGraph point 1
  have dim := unitThreshold_lastTickDimensionFour point
  refine weak_s4 _ (auxWord_projA_vc G dim M₁ M₂ r c _) (auxWord_projB_vc G dim M₁ M₂ r c _)
    (columns.image fun x => shellSample G c r x) h (shellSample_traces_card_le point c r columns)
    ?_
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
  exact ⟨shellSample G c r x, mem_image_of_mem _ (mem_filter.1 hx).1, (mem_filter.1 hx).2,
    disagreement_auxWord_subset G M₁ M₂ r c x⟩

public theorem udg_words_card_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) {k : ℕ} (c : Fin k → V) (columns : Finset V) (h : ℕ) :
    (columns.image (auxWord (thresholdGraph point 1) M₁ M₂ r c)).card ≤
      8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 +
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
    _ ≤ _ := Nat.add_le_add (udg_lightWords_card_le point M₁ M₂ r c columns h) card_image_le

public theorem sum_heavy_le {V : Type*} (G : SimpleGraph V) {k m : ℕ} (c : Fin k → V)
    (ρ : Fin m → ℤ) (hρ : Function.Injective ρ) (columns : Finset V) (h : ℕ) :
    (h + 1) * ∑ j, (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card ≤
      2 * k * columns.card := by
  calc (h + 1) * ∑ j, (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card
      = ∑ j, ∑ x ∈ columns.filter (fun x => ¬ (shellSample G c (ρ j) x).card ≤ h), (h + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ j, ∑ x ∈ columns, (shellSample G c (ρ j) x).card := by
        refine sum_le_sum fun j _ => ?_
        rw [sum_filter]
        refine sum_le_sum fun x _ => ?_
        split_ifs with hx <;> omega
    _ = ∑ x ∈ columns, ∑ j, (shellSample G c (ρ j) x).card := sum_comm
    _ ≤ ∑ _x ∈ columns, 2 * k :=
        sum_le_sum fun x _ => sum_card_shellSample_le G c ρ hρ x
    _ = 2 * k * columns.card := by rw [sum_const, smul_eq_mul, mul_comm]

public theorem sum_udg_words_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) {k m : ℕ} (c : Fin k → V) (ρ : Fin m → ℤ) (hρ : Function.Injective ρ)
    (columns : Finset V) (h : ℕ) :
    (h + 1) * ∑ j, (columns.image (auxWord (thresholdGraph point 1) M₁ M₂ (ρ j) c)).card ≤
      (h + 1) * m * (8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4) +
        2 * k * columns.card := by
  set G := thresholdGraph point 1
  set B := 8 * 6 ^ 7 * (k + 1) ^ 7 + 6 ^ 8 * 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4
  have each : ∀ j, (columns.image (auxWord G M₁ M₂ (ρ j) c)).card ≤
      B + (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card :=
    fun j => udg_words_card_le point M₁ M₂ (ρ j) c columns h
  have heavy := sum_heavy_le G c ρ hρ columns h
  calc (h + 1) * ∑ j, (columns.image (auxWord G M₁ M₂ (ρ j) c)).card
      ≤ (h + 1) * ∑ j, (B + (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j _ => each j)
    _ = (h + 1) * m * B +
          (h + 1) * ∑ j, (columns.filter fun x => ¬ (shellSample G c (ρ j) x).card ≤ h).card := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ _ := Nat.add_le_add_left heavy _

end BeyondImp033S4

#print axioms BeyondImp033S4.weak_s4
#print axioms BeyondImp033S4.weak_s4_const
#print axioms BeyondImp033S4.bShatters_masked_typedBall_card_le
#print axioms BeyondImp033S4.auxWord_projA_vc
#print axioms BeyondImp033S4.auxWord_projB_vc
#print axioms BeyondImp033S4.disagreement_auxWord_subset
#print axioms BeyondImp033S4.udg_lightWords_card_le
#print axioms BeyondImp033S4.udg_words_card_le
#print axioms BeyondImp033S4.sum_udg_words_le
