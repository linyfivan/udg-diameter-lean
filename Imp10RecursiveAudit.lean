module

public import Imp10ShrinkAudit

namespace ImproveAudit

open Finset BaselineAudit

public structure OrderChoices (X : Type*) [DecidableEq X] where
  arrange : Finset X → List X
  arrange_nodup : ∀ Y, (arrange Y).Nodup
  arrange_toFinset : ∀ Y, (arrange Y).toFinset = Y
  pick : Finset X → X
  pick_mem : ∀ C : Finset X, C.Nonempty → pick C ∈ C

section Level

variable {X : Type*} [DecidableEq X] {M S : ℕ}

@[expose] public def levelJ (S s : ℕ) : Finset (Fin S) := univ.filter (fun j => j.val < s)

public theorem card_levelJ {S s : ℕ} (h : s ≤ S) : (levelJ S s).card = s := by
  have e : (levelJ S s).map Fin.valEmbedding = range s := by
    ext n
    simp only [levelJ, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← card_map, e, card_range]

@[expose] public def sampleKey (membership : Fin M → X → Bool) (σ : Fin S → Fin M)
    (J : Finset (Fin S)) (x : X) : Finset (Fin M) :=
  (J.image σ).filter (fun i => membership i x = true)

public theorem sampleKey_eq_iff (membership : Fin M → X → Bool) (σ : Fin S → Fin M)
    (J : Finset (Fin S)) (x y : X) :
    sampleKey membership σ J x = sampleKey membership σ J y ↔ AgreeOn membership σ J x y := by
  constructor
  · intro h j hj
    have hm := congrArg (fun t => σ j ∈ t) h
    simp only [sampleKey, mem_filter, mem_image_of_mem σ hj, true_and, eq_iff_iff] at hm
    cases hx : membership (σ j) x <;> cases hy : membership (σ j) y <;> simp_all
  · intro h
    ext i
    simp only [sampleKey, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hm⟩
      exact ⟨⟨j, hj, rfl⟩, by rw [← h j hj]; exact hm⟩
    · rintro ⟨⟨j, hj, rfl⟩, hm⟩
      exact ⟨⟨j, hj, rfl⟩, by rw [h j hj]; exact hm⟩

@[expose] public def blockOf (membership : Fin M → X → Bool) (σ : Fin S → Fin M)
    (J : Finset (Fin S)) (Y : Finset X) (r : X) : Finset X :=
  Y.filter (fun y => sampleKey membership σ J y = sampleKey membership σ J r)

@[expose] public def repsOf (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (σ : Fin S → Fin M) (J : Finset (Fin S)) (Y : Finset X) : Finset X :=
  (Y.image (sampleKey membership σ J)).image
    (fun k => ch.pick (Y.filter (fun y => sampleKey membership σ J y = k)))

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (σ : Fin S → Fin M)
  (J : Finset (Fin S)) (Y : Finset X)

public theorem card_repsOf_le :
    (repsOf ch membership σ J Y).card ≤ (dualTraces Y (J.image σ) membership).card :=
  card_image_le

public theorem repsOf_spec {r : X} (hr : r ∈ repsOf ch membership σ J Y) :
    r ∈ Y ∧ ch.pick (blockOf membership σ J Y r) = r := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
  have hne : (Y.filter (fun y => sampleKey membership σ J y = sampleKey membership σ J x)).Nonempty :=
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hp := mem_filter.mp (ch.pick_mem _ hne)
  refine ⟨hp.1, ?_⟩
  unfold blockOf
  rw [hp.2]

public theorem repsOf_subset : repsOf ch membership σ J Y ⊆ Y :=
  fun _ hr => (repsOf_spec ch membership σ J Y hr).1

public theorem self_mem_blockOf {r : X} (hr : r ∈ Y) : r ∈ blockOf membership σ J Y r :=
  mem_filter.mpr ⟨hr, rfl⟩

public theorem exists_rep {x : X} (hx : x ∈ Y) :
    ∃ r ∈ repsOf ch membership σ J Y, x ∈ blockOf membership σ J Y r := by
  have hne : (blockOf membership σ J Y x).Nonempty := ⟨x, self_mem_blockOf membership σ J Y hx⟩
  have hp := mem_filter.mp (ch.pick_mem _ hne)
  refine ⟨ch.pick (blockOf membership σ J Y x), ?_, ?_⟩
  · exact mem_image.mpr ⟨_, mem_image_of_mem _ hx, rfl⟩
  · exact mem_filter.mpr ⟨hx, hp.2.symm⟩

public theorem blockOf_disjoint {r r' : X} (hr : r ∈ repsOf ch membership σ J Y)
    (hr' : r' ∈ repsOf ch membership σ J Y) (hne : r ≠ r') :
    Disjoint (blockOf membership σ J Y r) (blockOf membership σ J Y r') := by
  rw [disjoint_left]
  intro y hy hy'
  have hk : sampleKey membership σ J r = sampleKey membership σ J r' :=
    (mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2
  have hb : blockOf membership σ J Y r = blockOf membership σ J Y r' := by
    unfold blockOf; rw [hk]
  apply hne
  rw [← (repsOf_spec ch membership σ J Y hr).2, ← (repsOf_spec ch membership σ J Y hr').2, hb]

public theorem agree_of_mem_blockOf {r x y : X} (hx : x ∈ blockOf membership σ J Y r)
    (hy : y ∈ blockOf membership σ J Y r) : AgreeOn membership σ J x y :=
  (sampleKey_eq_iff membership σ J x y).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end Level

section Recursion

variable {X : Type*} [DecidableEq X] {M S : ℕ}

@[expose] public def recOrder (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)
    (ω : ℕ → Fin S → Fin M) (Y : Finset X) : List X :=
  if Y.card ≤ shrinkB c d then ch.arrange Y
  else if hR : (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y).card < Y.card then
    (recOrder ch membership c d (fun i => ω (i + 1))
        (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y)).flatMap
      (fun r => ch.arrange (blockOf membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y r))
  else ch.arrange Y
termination_by Y.card

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)

private theorem perm_expand (σ : Fin S → Fin M) (J : Finset (Fin S)) (Y : Finset X) (τ : List X)
    (hτ : τ.Nodup ∧ τ.toFinset = repsOf ch membership σ J Y) :
    (τ.flatMap fun r => ch.arrange (blockOf membership σ J Y r)).Nodup ∧
      (τ.flatMap fun r => ch.arrange (blockOf membership σ J Y r)).toFinset = Y := by
  have memτ : ∀ r, r ∈ τ ↔ r ∈ repsOf ch membership σ J Y := fun r => by
    rw [← hτ.2, List.mem_toFinset]
  have memA : ∀ (B : Finset X) x, x ∈ ch.arrange B ↔ x ∈ B := fun B x => by
    rw [← List.mem_toFinset, ch.arrange_toFinset]
  refine ⟨List.nodup_flatMap.mpr ⟨fun r _ => ch.arrange_nodup _, ?_⟩, ?_⟩
  · refine hτ.1.pairwise_of_forall_ne fun r hr r' hr' hne => ?_
    intro x hx hx'
    have hd := blockOf_disjoint ch membership σ J Y ((memτ r).mp hr) ((memτ r').mp hr') hne
    exact disjoint_left.mp hd ((memA _ x).mp hx) ((memA _ x).mp hx')
  · ext x
    simp only [List.mem_toFinset, List.mem_flatMap, memA, memτ]
    constructor
    · rintro ⟨r, _, hx⟩; exact (mem_filter.mp hx).1
    · intro hx; exact exists_rep ch membership σ J Y hx

public theorem recOrder_perm :
    ∀ (n : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X), Y.card = n →
      (recOrder ch membership c d ω Y).Nodup ∧ (recOrder ch membership c d ω Y).toFinset = Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω Y hn
    rw [recOrder]
    split_ifs with hB hR
    · exact ⟨ch.arrange_nodup _, ch.arrange_toFinset _⟩
    · exact perm_expand ch membership _ _ Y _
        (ih _ (hn ▸ hR) (fun i => ω (i + 1)) _ rfl)
    · exact ⟨ch.arrange_nodup _, ch.arrange_toFinset _⟩

public theorem length_recOrder (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    (recOrder ch membership c d ω Y).length = Y.card := by
  have h := recOrder_perm ch membership c d _ ω Y rfl
  rw [← List.toFinset_card_of_nodup h.1, h.2]

public theorem recOrder_reps_two_mul_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (σ : Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (hB : shrinkB c d < Y.card) :
    2 * (repsOf ch membership σ (levelJ S (shrinkS c d Y.card)) Y).card ≤ Y.card :=
  (Nat.mul_le_mul_left 2 (card_repsOf_le ch membership σ _ Y)).trans
    (two_mul_card_classes_le membership hc hd (dualTraceBound_restrictColumns hY membership hT) σ
      _ (card_levelJ hS) hB)

public theorem recOrder_reps_lt {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (σ : Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (hB : shrinkB c d < Y.card) :
    (repsOf ch membership σ (levelJ S (shrinkS c d Y.card)) Y).card < Y.card := by
  have := recOrder_reps_two_mul_le ch membership c d hc hd hT σ Y hY hS hB
  omega

public theorem recOrder_blocks {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (hB : shrinkB c d < Y.card) :
    recOrder ch membership c d ω Y =
      (recOrder ch membership c d (fun i => ω (i + 1))
          (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y)).flatMap
        (fun r => ch.arrange (blockOf membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y r)) := by
  rw [recOrder, if_neg (by omega),
    dif_pos (recOrder_reps_lt ch membership c d hc hd hT (ω 0) Y hY hS hB)]

public theorem orderCost_expand_le (σ : Fin S → Fin M) (J : Finset (Fin S)) (Y : Finset X)
    (τ : List X) (hτ : τ.Nodup ∧ τ.toFinset = repsOf ch membership σ J Y) :
    orderCost univ membership (τ.flatMap fun r => ch.arrange (blockOf membership σ J Y r)) ≤
      orderCost univ membership τ + 2 * Y.card * sampleW membership σ J Y := by
  set bs := τ.map fun r => (r, ch.arrange (blockOf membership σ J Y r))
  have memτ : ∀ r, r ∈ τ ↔ r ∈ repsOf ch membership σ J Y := fun r => by
    rw [← hτ.2, List.mem_toFinset]
  have memA : ∀ (B : Finset X) x, x ∈ ch.arrange B ↔ x ∈ B := fun B x => by
    rw [← List.mem_toFinset, ch.arrange_toFinset]
  have hflat : bs.flatMap Prod.snd = τ.flatMap fun r => ch.arrange (blockOf membership σ J Y r) := by
    simp only [bs, List.flatMap_map]
  have hfst : bs.map Prod.fst = τ := by simp only [bs, List.map_map]; exact List.map_id' τ
  have hW : BlocksWithin (crossDist univ membership) (sampleW membership σ J Y) bs := by
    intro rb hrb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrb
    have hrR := (memτ r).mp hr
    have hrY := (repsOf_spec ch membership σ J Y hrR).1
    refine ⟨(memA _ r).mpr (self_mem_blockOf membership σ J Y hrY), fun x hx y hy => ?_⟩
    have hx' := (memA _ x).mp hx
    have hy' := (memA _ y).mp hy
    exact crossDist_le_sampleW membership σ J Y (mem_filter.mp hx').1 (mem_filter.mp hy').1
      (agree_of_mem_blockOf membership σ J Y hx' hy')
  have hsize : blocksSize bs = Y.card := by
    have hp := perm_expand ch membership σ J Y τ hτ
    have hl : (bs.flatMap Prod.snd).length = blocksSize bs := by
      simp [blocksSize, List.length_flatMap]
    rw [← hl, hflat, ← List.toFinset_card_of_nodup hp.1, hp.2]
  have h := pairSum_flatMap_le (crossDist univ membership)
    (crossDist_triangle univ membership) _ bs hW
  rw [hflat, hfst, hsize] at h
  exact h

end Recursion

@[expose] public noncomputable def recBound (M c d : ℕ) (x : ℝ) : ℝ :=
  M * x ^ (1 - 1 / (d : ℝ)) *
    ((shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
      4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
        (2 * Real.log x + 1))

section Real

variable {M c d : ℕ}

private theorem theta_pos (hd : 2 ≤ d) : 0 < 1 - 1 / (d : ℝ) := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private theorem two_rpow_neg_lt_one (hd : 2 ≤ d) : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [theta_pos hd])

private theorem coefG_nonneg (hd : 2 ≤ d) :
    0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) := by
  have := two_rpow_neg_lt_one hd
  have : 0 ≤ (2 * c : ℝ) ^ (1 / (d : ℝ)) := by positivity
  apply div_nonneg <;> linarith

public theorem recBound_zero (hd : 2 ≤ d) : recBound M c d 0 = 0 := by
  unfold recBound
  rw [Real.zero_rpow (ne_of_gt (theta_pos hd))]
  ring

public theorem recBound_nonneg (hd : 2 ≤ d) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ recBound M c d x := by
  unfold recBound
  have := coefG_nonneg (c := c) hd
  have := Real.log_nonneg hx
  have : 0 ≤ (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) := by positivity
  have : 0 ≤ x ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (by linarith) _
  have : 0 ≤ (M : ℝ) := by positivity
  positivity

public theorem recBound_mono_nat (hd : 2 ≤ d) {k : ℕ} {x : ℝ} (hx : 1 ≤ x) (hk : (k : ℝ) ≤ x) :
    recBound M c d k ≤ recBound M c d x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.cast_zero, recBound_zero hd]; exact recBound_nonneg hd hx
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  unfold recBound
  have hG := coefG_nonneg (c := c) hd
  have hl : Real.log k ≤ Real.log x := Real.log_le_log (by linarith) hk
  have hl0 := Real.log_nonneg hk1
  have hA : 0 ≤ (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) := by positivity
  have hp : (k : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ x ^ (1 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hk (theta_pos hd).le
  have hp0 : 0 ≤ (k : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hbr : (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
        4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
          (2 * Real.log k + 1) ≤
      (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
        4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
          (2 * Real.log x + 1) := by
    gcongr
  have hbr0 : 0 ≤ (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
        4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
          (2 * Real.log k + 1) := by positivity
  calc (M : ℝ) * (k : ℝ) ^ (1 - 1 / (d : ℝ)) * _ ≤ (M : ℝ) * x ^ (1 - 1 / (d : ℝ)) * _ := by
        gcongr
    _ ≤ _ := by
        gcongr

public theorem recBound_half_le (hd : 2 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    recBound M c d (x / 2) ≤ (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d x := by
  unfold recBound
  set θ := 1 - 1 / (d : ℝ)
  set A := (shrinkB c d : ℝ) ^ (1 / (d : ℝ))
  set G := 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-θ))
  have hG : 0 ≤ G := coefG_nonneg hd
  have hl : Real.log (x / 2) ≤ Real.log x :=
    Real.log_le_log (by linarith) (by linarith)
  have hdiv : (x / 2) ^ θ = (2 : ℝ) ^ (-θ) * x ^ θ := by
    rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have hp0 : 0 ≤ (2 : ℝ) ^ (-θ) * x ^ θ := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) θ
    positivity
  have hM : 0 ≤ (M : ℝ) := by positivity
  rw [hdiv]
  have : A + G * (2 * Real.log (x / 2) + 1) ≤ A + G * (2 * Real.log x + 1) := by gcongr
  calc (M : ℝ) * ((2 : ℝ) ^ (-θ) * x ^ θ) * (A + G * (2 * Real.log (x / 2) + 1))
      ≤ (M : ℝ) * ((2 : ℝ) ^ (-θ) * x ^ θ) * (A + G * (2 * Real.log x + 1)) := by gcongr
    _ = _ := by ring

public theorem recBound_base (hd : 2 ≤ d) {K : ℕ} (hK : K ≤ shrinkB c d) :
    (((K - 1) * M : ℕ) : ℝ) ≤ recBound M c d K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp [recBound_zero hd]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := (by exact_mod_cast hd); linarith
  have hsplit : (K : ℝ) = (K : ℝ) ^ (1 - 1 / (d : ℝ)) * (K : ℝ) ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]; simp
  have hroot : (K : ℝ) ^ (1 / (d : ℝ)) ≤ (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK) (by positivity)
  have hG := coefG_nonneg (c := c) hd
  have hl := Real.log_nonneg hK1
  have hp0 : 0 ≤ (K : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
  have hM : 0 ≤ (M : ℝ) := by positivity
  unfold recBound
  calc (((K - 1) * M : ℕ) : ℝ) ≤ (K : ℝ) * M := by
        push_cast [Nat.cast_sub hK0]
        nlinarith
    _ = M * (K : ℝ) ^ (1 - 1 / (d : ℝ)) * (K : ℝ) ^ (1 / (d : ℝ)) := by
        rw [mul_assoc, ← hsplit]; ring
    _ ≤ M * (K : ℝ) ^ (1 - 1 / (d : ℝ)) * ((shrinkB c d : ℝ) ^ (1 / (d : ℝ))) := by gcongr
    _ ≤ _ := by
        gcongr
        have : 0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
            (2 * Real.log K + 1) := by positivity
        linarith

public theorem recBound_step (hc : 1 ≤ c) (hd : 2 ≤ d) {K s : ℕ} (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hroot : ((K : ℝ) / (2 * c)) ^ ((1 : ℝ) / d) ≤ 2 * s) :
    (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d K +
        2 * K * ((M : ℝ) / s * (2 * Real.log K + 1)) ≤ recBound M c d K := by
  set θ := 1 - 1 / (d : ℝ) with hθ
  set e := 1 / (d : ℝ) with he
  set q := (2 : ℝ) ^ (-θ)
  set A := (shrinkB c d : ℝ) ^ e
  set L := 2 * Real.log K + 1
  set G := 4 * (2 * c : ℝ) ^ e / (1 - q)
  have hq : q < 1 := two_rpow_neg_lt_one hd
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL : 0 ≤ L := by have := Real.log_nonneg hK1; simp only [L]; linarith
  have hM : 0 ≤ (M : ℝ) := by positivity
  have hcr : (0 : ℝ) < 2 * c := by have : (1 : ℝ) ≤ c := (by exact_mod_cast hc); linarith
  have hce : 0 < (2 * c : ℝ) ^ e := Real.rpow_pos_of_pos hcr _
  have hKe : 0 < (K : ℝ) ^ e := Real.rpow_pos_of_pos (by linarith) _
  have hKθ : 0 ≤ (K : ℝ) ^ θ := by positivity
  have hsplit : (K : ℝ) = (K : ℝ) ^ θ * (K : ℝ) ^ e := by
    rw [← Real.rpow_add (by linarith)]; simp [θ, e]

  have hroot' : (K : ℝ) ^ e ≤ 2 * s * (2 * c : ℝ) ^ e := by
    rw [Real.div_rpow (by linarith) hcr.le, div_le_iff₀ hce] at hroot
    exact hroot
  have hKs : (K : ℝ) / s ≤ 2 * (2 * c : ℝ) ^ e * (K : ℝ) ^ θ := by
    rw [div_le_iff₀ (by linarith)]
    calc (K : ℝ) = (K : ℝ) ^ θ * (K : ℝ) ^ e := hsplit
      _ ≤ (K : ℝ) ^ θ * (2 * s * (2 * c : ℝ) ^ e) := by gcongr
      _ = 2 * (2 * c : ℝ) ^ e * (K : ℝ) ^ θ * s := by ring
  have hcross : 2 * K * ((M : ℝ) / s * L) ≤ 4 * (2 * c : ℝ) ^ e * M * (K : ℝ) ^ θ * L := by
    have e1 : 2 * K * ((M : ℝ) / s * L) = 2 * M * L * ((K : ℝ) / s) := by ring
    rw [e1]
    have : 0 ≤ 2 * (M : ℝ) * L := by positivity
    calc 2 * (M : ℝ) * L * ((K : ℝ) / s) ≤ 2 * M * L * (2 * (2 * c : ℝ) ^ e * (K : ℝ) ^ θ) := by
          gcongr
      _ = _ := by ring
  have hGq : G * (1 - q) = 4 * (2 * c : ℝ) ^ e := by
    simp only [G]; field_simp [ne_of_gt (sub_pos.mpr hq)]
  have hA : 0 ≤ A := by positivity
  have hRB : recBound M c d K = M * (K : ℝ) ^ θ * (A + G * L) := rfl
  rw [hRB]
  have hMK : 0 ≤ (M : ℝ) * (K : ℝ) ^ θ := by positivity
  calc q * (M * (K : ℝ) ^ θ * (A + G * L)) + 2 * K * ((M : ℝ) / s * L)
      ≤ q * (M * (K : ℝ) ^ θ * (A + G * L)) + 4 * (2 * c : ℝ) ^ e * M * (K : ℝ) ^ θ * L := by
        linarith
    _ = q * (M * (K : ℝ) ^ θ * A) + (M * (K : ℝ) ^ θ) * (G * L) * (q + (1 - q)) := by
        rw [← hGq]; ring
    _ ≤ M * (K : ℝ) ^ θ * A + (M * (K : ℝ) ^ θ) * (G * L) * (q + (1 - q)) := by
        have : 0 ≤ M * (K : ℝ) ^ θ * A := by positivity
        nlinarith
    _ = M * (K : ℝ) ^ θ * (A + G * L) := by ring

end Real

section Expectation

variable {X : Type*} [DecidableEq X] {M S : ℕ}

@[expose] public def extTape {D : ℕ} (z : Fin S → Fin M) (ω : Fin D → Fin S → Fin M) :
    ℕ → Fin S → Fin M :=
  fun i => if h : i < D then ω ⟨i, h⟩ else z

public theorem extTape_cons_zero {D : ℕ} (z : Fin S → Fin M) (a : Fin S → Fin M)
    (f : Fin D → Fin S → Fin M) : extTape z (Fin.cons a f : Fin (D + 1) → Fin S → Fin M) 0 = a := by
  simp [extTape]

public theorem extTape_cons_succ {D : ℕ} (z : Fin S → Fin M) (a : Fin S → Fin M)
    (f : Fin D → Fin S → Fin M) :
    (fun i => extTape z (Fin.cons a f : Fin (D + 1) → Fin S → Fin M) (i + 1)) = extTape z f := by
  funext i
  unfold extTape
  by_cases h : i < D
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => Fin S → Fin M) a f ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

private def consEquiv (D : ℕ) (T : Type*) : T × (Fin D → T) ≃ (Fin (D + 1) → T) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by simp
  right_inv ω := by simp

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)

public theorem uavg_orderCost_recOrder_le {X0 : Finset X} (hM : 0 < M) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hT : DualTraceBound X0 membership c d) (z : Fin S → Fin M) :
    ∀ (D : ℕ) (Y : Finset X), Y ⊆ X0 → shrinkS c d Y.card ≤ S → Y.card ≤ shrinkB c d * 2 ^ D →
      uavg (fun ω : Fin D → Fin S → Fin M =>
          (orderCost univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ)) ≤
        recBound M c d Y.card := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin S → Fin M) := ⟨z⟩
  intro D
  induction D with
  | zero =>
    intro Y _ _ hD
    rw [pow_zero, mul_one] at hD
    refine (uavg_mono fun ω => ?_).trans (le_of_eq (uavg_const _))
    rw [recOrder, if_pos hD]
    have h1 := orderCost_le univ membership (ch.arrange Y)
    have hl : (ch.arrange Y).length = Y.card := by
      rw [← List.toFinset_card_of_nodup (ch.arrange_nodup Y), ch.arrange_toFinset]
    rw [hl, card_univ, Fintype.card_fin] at h1
    exact (Nat.cast_le.mpr h1).trans (recBound_base hd hD)
  | succ D ih =>
    intro Y hY hS hD
    by_cases hB : Y.card ≤ shrinkB c d
    · refine (uavg_mono fun ω => ?_).trans (le_of_eq (uavg_const _))
      rw [recOrder, if_pos hB]
      have h1 := orderCost_le univ membership (ch.arrange Y)
      have hl : (ch.arrange Y).length = Y.card := by
        rw [← List.toFinset_card_of_nodup (ch.arrange_nodup Y), ch.arrange_toFinset]
      rw [hl, card_univ, Fintype.card_fin] at h1
      exact (Nat.cast_le.mpr h1).trans (recBound_base hd hB)
    rw [not_le] at hB
    set K := Y.card
    set s := shrinkS c d K
    set J := levelJ S s
    have hJ : J.card = s := card_levelJ hS
    have hs3 : 3 ≤ s := three_le_shrinkS hB hc hd1
    have hK1 : 1 ≤ K := by unfold shrinkB at hB; omega

    rw [← uavg_equiv (consEquiv D (Fin S → Fin M)), uavg_prod]
    have inner : ∀ a : Fin S → Fin M,
        uavg (fun f : Fin D → Fin S → Fin M =>
            (orderCost univ membership
              (recOrder ch membership c d (extTape z ((consEquiv D (Fin S → Fin M)) (a, f))) Y) : ℝ)) ≤
          (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d K +
            2 * K * (sampleW membership a J Y : ℝ) := by
      intro a
      set R := repsOf ch membership a J Y
      have hR2 : 2 * R.card ≤ K := recOrder_reps_two_mul_le ch membership c d hc hd1 hT a Y hY hS hB
      have hRY : R ⊆ X0 := (repsOf_subset ch membership a J Y).trans hY
      have hRS : shrinkS c d R.card ≤ S :=
        (shrinkS_mono (card_le_card (repsOf_subset ch membership a J Y))).trans hS
      have hRD : R.card ≤ shrinkB c d * 2 ^ D := by
        rw [show shrinkB c d * 2 ^ (D + 1) = 2 * (shrinkB c d * 2 ^ D) by ring] at hD; omega
      have pointwise : ∀ f : Fin D → Fin S → Fin M,
          (orderCost univ membership
            (recOrder ch membership c d (extTape z ((consEquiv D (Fin S → Fin M)) (a, f))) Y) : ℝ) ≤
          (orderCost univ membership (recOrder ch membership c d (extTape z f) R) : ℝ) +
            2 * K * (sampleW membership a J Y : ℝ) := by
        intro f
        have hω0 : extTape z ((consEquiv D (Fin S → Fin M)) (a, f)) 0 = a :=
          extTape_cons_zero z a f
        have hωs : (fun i => extTape z ((consEquiv D (Fin S → Fin M)) (a, f)) (i + 1)) =
            extTape z f := extTape_cons_succ z a f
        rw [recOrder_blocks ch membership c d hc hd1 hT _ Y hY hS hB, hωs, hω0]
        have hτ := recOrder_perm ch membership c d _ (extTape z f) R rfl
        have := orderCost_expand_le ch membership a J Y _ hτ
        exact_mod_cast this
      calc _ ≤ uavg (fun f : Fin D → Fin S → Fin M =>
              (orderCost univ membership (recOrder ch membership c d (extTape z f) R) : ℝ) +
                2 * K * (sampleW membership a J Y : ℝ)) := uavg_mono pointwise
        _ = uavg (fun f : Fin D → Fin S → Fin M =>
              (orderCost univ membership (recOrder ch membership c d (extTape z f) R) : ℝ)) +
                2 * K * (sampleW membership a J Y : ℝ) := by
            rw [uavg_add, uavg_const]
        _ ≤ recBound M c d R.card + 2 * K * (sampleW membership a J Y : ℝ) := by
            gcongr; exact ih R hRY hRS hRD
        _ ≤ recBound M c d ((K : ℝ) / 2) + 2 * K * (sampleW membership a J Y : ℝ) := by
            gcongr
            refine recBound_mono_nat hd ?_ ?_
            · have : (2 : ℝ) ≤ K := by
                have : 2 ≤ K := by have := four_le_K hB hc hd1; omega
                exact_mod_cast this
              linarith
            · rw [le_div_iff₀ (by norm_num)]
              have : ((2 * R.card : ℕ) : ℝ) ≤ K := by exact_mod_cast hR2
              push_cast at this
              linarith
        _ ≤ _ := by
            gcongr
            exact recBound_half_le hd (by exact_mod_cast hK1)
    have hW := uavg_sampleW_le hM membership J (by omega) Y
    rw [hJ] at hW
    calc _ ≤ uavg (fun a : Fin S → Fin M =>
            (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d K +
              2 * K * (sampleW membership a J Y : ℝ)) := uavg_mono inner
      _ = (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d K +
            2 * K * uavg (fun a : Fin S → Fin M => (sampleW membership a J Y : ℝ)) := by
          rw [uavg_add, uavg_const, uavg_mul_left]
      _ ≤ (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) * recBound M c d K +
            2 * K * ((M : ℝ) / s * (2 * Real.log K + 1)) := by
          gcongr
      _ ≤ recBound M c d K :=
          recBound_step hc hd hK1 (by omega) (rpow_le_two_mul_shrinkS hB hc hd1)

public theorem uavg_totalRuns_recOrder_le {X0 : Finset X} (hM : 0 < M) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hT : DualTraceBound X0 membership c d) (z : Fin S → Fin M) (D : ℕ) (Y : Finset X)
    (hY : Y ⊆ X0) (hS : shrinkS c d Y.card ≤ S) (hD : Y.card ≤ shrinkB c d * 2 ^ D) :
    uavg (fun ω : Fin D → Fin S → Fin M =>
        (totalRuns univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ)) ≤
      M + recBound M c d Y.card / 2 := by
  have : Nonempty (Fin S → Fin M) := ⟨z⟩
  have hC := uavg_orderCost_recOrder_le ch membership c d hM hc hd hT z D Y hY hS hD
  have pointwise : ∀ ω : Fin D → Fin S → Fin M,
      (totalRuns univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ) ≤
        M + (1 / 2) * (orderCost univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ) := by
    intro ω
    have h := two_mul_totalRuns_le univ membership (recOrder ch membership c d (extTape z ω) Y)
    rw [card_univ, Fintype.card_fin] at h
    have : (2 * (totalRuns univ membership (recOrder ch membership c d (extTape z ω) Y)) : ℝ) ≤
        2 * M + (orderCost univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ) := by
      exact_mod_cast h
    linarith
  calc _ ≤ uavg (fun ω : Fin D → Fin S → Fin M => (M : ℝ) + (1 / 2) *
          (orderCost univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ)) :=
        uavg_mono pointwise
    _ = M + (1 / 2) * uavg (fun ω : Fin D → Fin S → Fin M =>
          (orderCost univ membership (recOrder ch membership c d (extTape z ω) Y) : ℝ)) := by
        rw [uavg_add, uavg_const, uavg_mul_left]
    _ ≤ M + recBound M c d Y.card / 2 := by linarith

end Expectation

#print axioms recOrder_perm
#print axioms recOrder_blocks
#print axioms recOrder_reps_lt
#print axioms orderCost_expand_le
#print axioms recBound_step
#print axioms recBound_base
#print axioms recBound_half_le
#print axioms uavg_orderCost_recOrder_le
#print axioms uavg_totalRuns_recOrder_le

end ImproveAudit
