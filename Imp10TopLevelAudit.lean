module

public import Imp10RecursiveAudit
public import Section74MaxCrossAudit
public import SampleMomentAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section Classes

variable {X κT : Type*} [DecidableEq X] [DecidableEq κT] (ch : OrderChoices X) (κ : X → κT)
  (Y : Finset X)

@[expose] public def blockK (r : X) : Finset X := Y.filter (fun y => κ y = κ r)

@[expose] public def repsK : Finset X :=
  (Y.image κ).image (fun k => ch.pick (Y.filter (fun y => κ y = k)))

public theorem card_repsK_le : (repsK ch κ Y).card ≤ (Y.image κ).card := card_image_le

public theorem repsK_spec {r : X} (hr : r ∈ repsK ch κ Y) :
    r ∈ Y ∧ ch.pick (blockK κ Y r) = r := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
  have hne : (Y.filter (fun y => κ y = κ x)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hp := mem_filter.mp (ch.pick_mem _ hne)
  refine ⟨hp.1, ?_⟩
  unfold blockK
  rw [hp.2]

public theorem repsK_subset : repsK ch κ Y ⊆ Y := fun _ hr => (repsK_spec ch κ Y hr).1

public theorem exists_repK {x : X} (hx : x ∈ Y) :
    ∃ r ∈ repsK ch κ Y, x ∈ blockK κ Y r ∧ κ r = κ x := by
  have hne : (blockK κ Y x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hp := mem_filter.mp (ch.pick_mem _ hne)
  refine ⟨ch.pick (blockK κ Y x), ?_, mem_filter.mpr ⟨hx, hp.2.symm⟩, hp.2⟩
  exact mem_image.mpr ⟨_, mem_image_of_mem _ hx, rfl⟩

public theorem blockK_disjoint {r r' : X} (hr : r ∈ repsK ch κ Y) (hr' : r' ∈ repsK ch κ Y)
    (hne : r ≠ r') : Disjoint (blockK κ Y r) (blockK κ Y r') := by
  rw [disjoint_left]
  intro y hy hy'
  have hk : κ r = κ r' := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2
  have hb : blockK κ Y r = blockK κ Y r' := by unfold blockK; rw [hk]
  apply hne
  rw [← (repsK_spec ch κ Y hr).2, ← (repsK_spec ch κ Y hr').2, hb]

public theorem permK_expand (τ : List X) (hτ : τ.Nodup ∧ τ.toFinset = repsK ch κ Y) :
    (τ.flatMap fun r => ch.arrange (blockK κ Y r)).Nodup ∧
      (τ.flatMap fun r => ch.arrange (blockK κ Y r)).toFinset = Y := by
  have memτ : ∀ r, r ∈ τ ↔ r ∈ repsK ch κ Y := fun r => by rw [← hτ.2, List.mem_toFinset]
  have memA : ∀ (B : Finset X) x, x ∈ ch.arrange B ↔ x ∈ B := fun B x => by
    rw [← List.mem_toFinset, ch.arrange_toFinset]
  refine ⟨List.nodup_flatMap.mpr ⟨fun r _ => ch.arrange_nodup _, ?_⟩, ?_⟩
  · refine hτ.1.pairwise_of_forall_ne fun r hr r' hr' hne => ?_
    intro x hx hx'
    exact disjoint_left.mp (blockK_disjoint ch κ Y ((memτ r).mp hr) ((memτ r').mp hr') hne)
      ((memA _ x).mp hx) ((memA _ x).mp hx')
  · ext x
    simp only [List.mem_toFinset, List.mem_flatMap, memA, memτ]
    constructor
    · rintro ⟨r, _, hx⟩; exact (mem_filter.mp hx).1
    · intro hx
      obtain ⟨r, hr, hxr, _⟩ := exists_repK ch κ Y hx
      exact ⟨r, hr, hxr⟩

public theorem orderCostK_expand_le {M : ℕ} (membership : Fin M → X → Bool) (W : ℕ)
    (hW : ∀ x ∈ Y, ∀ y ∈ Y, κ x = κ y → crossDist univ membership x y ≤ W)
    (τ : List X) (hτ : τ.Nodup ∧ τ.toFinset = repsK ch κ Y) :
    orderCost univ membership (τ.flatMap fun r => ch.arrange (blockK κ Y r)) ≤
      orderCost univ membership τ + 2 * Y.card * W := by
  set bs := τ.map fun r => (r, ch.arrange (blockK κ Y r))
  have memτ : ∀ r, r ∈ τ ↔ r ∈ repsK ch κ Y := fun r => by rw [← hτ.2, List.mem_toFinset]
  have memA : ∀ (B : Finset X) x, x ∈ ch.arrange B ↔ x ∈ B := fun B x => by
    rw [← List.mem_toFinset, ch.arrange_toFinset]
  have hflat : bs.flatMap Prod.snd = τ.flatMap fun r => ch.arrange (blockK κ Y r) := by
    simp only [bs, List.flatMap_map]
  have hfst : bs.map Prod.fst = τ := by simp only [bs, List.map_map]; exact List.map_id' τ
  have hB : BlocksWithin (crossDist univ membership) W bs := by
    intro rb hrb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrb
    have hrY := (repsK_spec ch κ Y ((memτ r).mp hr)).1
    refine ⟨(memA _ r).mpr (mem_filter.mpr ⟨hrY, rfl⟩), fun x hx y hy => ?_⟩
    have hx' := mem_filter.mp ((memA _ x).mp hx)
    have hy' := mem_filter.mp ((memA _ y).mp hy)
    exact hW x hx'.1 y hy'.1 (hx'.2.trans hy'.2.symm)
  have hsize : blocksSize bs = Y.card := by
    have hp := permK_expand ch κ Y τ hτ
    have hl : (bs.flatMap Prod.snd).length = blocksSize bs := by
      simp [blocksSize, List.length_flatMap]
    rw [← hl, hflat, ← List.toFinset_card_of_nodup hp.1, hp.2]
  have h := pairSum_flatMap_le (crossDist univ membership)
    (crossDist_triangle univ membership) _ bs hB
  rw [hflat, hfst, hsize] at h
  exact h

public theorem expandK_respects (τ : List X) (hτ : τ.Nodup ∧ τ.toFinset = repsK ch κ Y)
    {x : X} (hx : x ∈ Y) :
    ∃ A B : List X, (τ.flatMap fun r => ch.arrange (blockK κ Y r)) =
        A ++ ch.arrange (blockK κ Y x) ++ B ∧ ∀ y ∈ A ++ B, κ y ≠ κ x := by
  set bs := τ.map fun r => (r, ch.arrange (blockK κ Y r))
  have hflat : bs.flatMap Prod.snd = τ.flatMap fun r => ch.arrange (blockK κ Y r) := by
    simp only [bs, List.flatMap_map]
  obtain ⟨r, hr, hxr, hkr⟩ := exists_repK ch κ Y hx
  have hrτ : r ∈ τ := by rw [← List.mem_toFinset, hτ.2]; exact hr
  obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hrτ
  have hjb : j < bs.length := by simp [bs, hj]
  have hbj : bs[j] = (r, ch.arrange (blockK κ Y r)) := by simp [bs, hjr]
  have hblock : blockK κ Y r = blockK κ Y x := by unfold blockK; rw [hkr]
  have hp := permK_expand ch κ Y τ hτ
  refine ⟨(bs.take j).flatMap Prod.snd, (bs.drop (j + 1)).flatMap Prod.snd, ?_, ?_⟩
  · rw [← hflat, flatMap_contiguous bs j hjb, hbj, hblock]
  · intro y hy hky
    have hyY : y ∈ Y := by
      have : y ∈ bs.flatMap Prod.snd := by
        rw [flatMap_contiguous bs j hjb]
        rcases List.mem_append.mp hy with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      rw [hflat, ← List.mem_toFinset, hp.2] at this
      exact this
    have hyb : y ∈ bs[j].2 := by
      rw [hbj, ← List.mem_toFinset, ch.arrange_toFinset]
      exact mem_filter.mpr ⟨hyY, hky.trans hkr.symm⟩
    have hnd : (bs.flatMap Prod.snd).Nodup := by rw [hflat]; exact hp.1
    have := nodup_flatMap_block_disjoint bs j hjb hnd y hyb
    rcases List.mem_append.mp hy with h | h
    · exact this.1 h
    · exact this.2 h

end Classes

section Final

variable {X : Type*} [DecidableEq X] {M S : ℕ}

@[expose] public def topKey (membership : Fin M → X → Bool) (b : Fin M → Bool) (x : X) :
    Finset (Fin M) :=
  (univ.filter (fun i => b i = true)).filter (fun i => membership i x = true)

@[expose] public def finalOrder (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)
    (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X) : List X :=
  (recOrder ch membership c d ω (repsK ch (topKey membership b) Y)).flatMap
    (fun r => ch.arrange (blockK (topKey membership b) Y r))

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)

public theorem card_repsK_topKey_le {Y : Finset X} (hT : DualTraceBound Y membership c d)
    (b : Fin M → Bool) :
    (repsK ch (topKey membership b) Y).card ≤
      c * ((univ.filter (fun i => b i = true)).card + 1) ^ d :=
  (card_repsK_le ch _ Y).trans (hT _)

public theorem crossDist_le_maxClassCrossing (b : Fin M → Bool) (Y : Finset X) {x y : X}
    (hx : x ∈ Y) (hy : y ∈ Y) (h : topKey membership b x = topKey membership b y) :
    crossDist univ membership x y ≤ maxClassCrossing b univ Y membership := by
  have hsep : ∀ i ∈ separatingRows univ membership x y, b i = false := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    by_contra hb
    have hb' : b i = true := by simpa using hb
    have hm := congrArg (fun t => i ∈ t) h
    simp only [topKey, mem_filter, mem_univ, true_and, hb', eq_iff_iff] at hm
    apply hne
    cases hxi : membership i x <;> cases hyi : membership i y <;> simp_all
  have hmem : (x, y) ∈ (Y ×ˢ Y).filter (fun pair : X × X =>
      ∀ i ∈ separatingRows univ membership pair.1 pair.2, b i = false) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hsep⟩
  unfold crossDist maxClassCrossing
  apply Finset.le_sup (f := fun pair : X × X => (separatingRows univ membership pair.1 pair.2).card)
    (b := (x, y))
  simp only [mem_filter, mem_product]
  exact ⟨⟨hx, hy⟩, hsep⟩

public theorem finalOrder_perm (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    (finalOrder ch membership c d b ω Y).Nodup ∧ (finalOrder ch membership c d b ω Y).toFinset = Y :=
  permK_expand ch _ Y _ (recOrder_perm ch membership c d _ ω _ rfl)

public theorem finalOrder_respects (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    {x : X} (hx : x ∈ Y) :
    ∃ A B : List X, finalOrder ch membership c d b ω Y =
        A ++ ch.arrange (blockK (topKey membership b) Y x) ++ B ∧
      ∀ y ∈ A ++ B, topKey membership b y ≠ topKey membership b x :=
  expandK_respects ch _ Y _ (recOrder_perm ch membership c d _ ω _ rfl) hx

public theorem uavg_finalOrder_le (hM : 0 < M) (hc : 1 ≤ c) (hd : 2 ≤ d) {Y : Finset X}
    (hT : DualTraceBound Y membership c d) (z : Fin S → Fin M) (D : ℕ)
    (hS : shrinkS c d Y.card ≤ S) (hD : Y.card ≤ shrinkB c d * 2 ^ D) (b : Fin M → Bool) :
    uavg (fun ω : Fin D → Fin S → Fin M =>
        (orderCost univ membership (finalOrder ch membership c d b (extTape z ω) Y) : ℝ)) ≤
      recBound M c d (repsK ch (topKey membership b) Y).card +
        2 * Y.card * (maxClassCrossing b univ Y membership : ℝ) := by
  have : Nonempty (Fin S → Fin M) := ⟨z⟩
  set R := repsK ch (topKey membership b) Y
  have hRY : R ⊆ Y := repsK_subset ch _ Y
  have hRS : shrinkS c d R.card ≤ S := (shrinkS_mono (card_le_card hRY)).trans hS
  have hRD : R.card ≤ shrinkB c d * 2 ^ D := (card_le_card hRY).trans hD
  have pointwise : ∀ ω : Fin D → Fin S → Fin M,
      (orderCost univ membership (finalOrder ch membership c d b (extTape z ω) Y) : ℝ) ≤
        (orderCost univ membership (recOrder ch membership c d (extTape z ω) R) : ℝ) +
          2 * Y.card * (maxClassCrossing b univ Y membership : ℝ) := by
    intro ω
    have := orderCostK_expand_le ch (topKey membership b) Y membership
      (maxClassCrossing b univ Y membership)
      (fun x hx y hy h => crossDist_le_maxClassCrossing membership b Y hx hy h) _
      (recOrder_perm ch membership c d _ (extTape z ω) R rfl)
    exact_mod_cast this
  calc _ ≤ uavg (fun ω : Fin D → Fin S → Fin M =>
          (orderCost univ membership (recOrder ch membership c d (extTape z ω) R) : ℝ) +
            2 * Y.card * (maxClassCrossing b univ Y membership : ℝ)) := uavg_mono pointwise
    _ = uavg (fun ω : Fin D → Fin S → Fin M =>
          (orderCost univ membership (recOrder ch membership c d (extTape z ω) R) : ℝ)) +
            2 * Y.card * (maxClassCrossing b univ Y membership : ℝ) := by
        rw [uavg_add, uavg_const]
    _ ≤ _ := by
        gcongr
        exact uavg_orderCost_recOrder_le ch membership c d hM hc hd hT z D R hRY hRS hRD

end Final

@[expose] public noncomputable def logFactor (c d n : ℕ) : ℝ :=
  (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
    4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) *
      (2 * Real.log n + 1)

public theorem logFactor_nonneg {c d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) : 0 ≤ logFactor c d n := by
  unfold logFactor
  have hθ : 0 < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hq : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have : 0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) := by
    apply div_nonneg (by positivity); linarith
  positivity

public theorem recBound_le_of_classes {M c d Q Z n : ℕ} (hc : 1 ≤ c) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hQ : Q ≤ c * (Z + 1) ^ d) (hQn : Q ≤ n) :
    recBound M c d Q ≤
      M * (c : ℝ) ^ (1 - 1 / (d : ℝ)) * ((Z + 1 : ℝ) ^ (d - 1)) * logFactor c d n := by
  have hH := logFactor_nonneg (c := c) hd hn
  have hθ : 0 < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hM : 0 ≤ (M : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos Q with rfl | hQ0
  · have : recBound M c d (0 : ℕ) = 0 := by
      unfold recBound; rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt hθ)]; ring
    rw [this]; positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ0
  have hQr : (Q : ℝ) ≤ c * (Z + 1 : ℝ) ^ d := by exact_mod_cast hQ

  have hpow : (Q : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (c : ℝ) ^ (1 - 1 / (d : ℝ)) * (Z + 1 : ℝ) ^ (d - 1) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (Q : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ ((c : ℝ) * (Z + 1 : ℝ) ^ d) ^ (1 - 1 / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hQr hθ.le
      _ = (c : ℝ) ^ (1 - 1 / (d : ℝ)) * ((Z + 1 : ℝ) ^ d) ^ (1 - 1 / (d : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (c : ℝ) ^ (1 - 1 / (d : ℝ)) * (Z + 1 : ℝ) ^ (d - 1) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
          congr 1
          rw [Nat.cast_sub (by omega)]
          field_simp
          push_cast
          ring
  have hlog : logFactor c d Q ≤ logFactor c d n := by
    unfold logFactor
    have hq : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) := by
      apply div_nonneg (by positivity); linarith
    have : Real.log Q ≤ Real.log n := Real.log_le_log (by linarith) (by exact_mod_cast hQn)
    gcongr
  have hQH : 0 ≤ logFactor c d Q := logFactor_nonneg hd hQ0
  have hRB : recBound M c d Q = M * (Q : ℝ) ^ (1 - 1 / (d : ℝ)) * logFactor c d Q := rfl
  rw [hRB]
  calc (M : ℝ) * (Q : ℝ) ^ (1 - 1 / (d : ℝ)) * logFactor c d Q
      ≤ M * ((c : ℝ) ^ (1 - 1 / (d : ℝ)) * (Z + 1 : ℝ) ^ (d - 1)) * logFactor c d n := by
        gcongr
    _ = _ := by ring

section Expect

variable {X : Type*} [DecidableEq X] {M S : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem measurable_ofDraw'' {draw : Fin M → Ω → Bool} (meas : ∀ i, Measurable (draw i))
    (F : (Fin M → Bool) → ℝ≥0∞) : Measurable fun ω ↦ F (fun i ↦ draw i ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

private theorem iIndepSet_hit' [IsProbabilityMeasure P] {draw : Fin M → Ω → Bool}
    (independent : iIndepFun draw P) (meas : ∀ i, Measurable (draw i)) :
    iIndepSet (fun i ↦ draw i ⁻¹' {true}) P := by
  rw [iIndepSet_iff_meas_biInter fun i ↦ meas i (measurableSet_singleton true)]
  intro s
  exact independent.measure_inter_preimage_eq_mul s
    (sets := fun _ ↦ {true}) fun _ _ ↦ measurableSet_singleton true

private theorem card_hit_eq_eventCount (draw : Fin M → Ω → Bool) (ω : Ω) :
    (univ.filter (fun i => draw i ω = true)).card =
      eventCount univ (fun i ↦ draw i ⁻¹' {true}) ω := by
  unfold eventCount
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : draw i ω = true
  · simp [h, Set.indicator_of_mem (show ω ∈ draw i ⁻¹' {true} from h)]
  · simp [h, Set.indicator_of_notMem (show ω ∉ draw i ⁻¹' {true} from h)]

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)

public theorem lintegral_finalOrder_cost_le [IsProbabilityMeasure P] (hM : 0 < M) (hc : 1 ≤ c)
    (hd : 2 ≤ d) {Y : Finset X} {n : ℕ} (hn : 1 ≤ n) (hYn : Y.card ≤ n)
    (hT : DualTraceBound Y membership c d) (z : Fin S → Fin M) (D : ℕ)
    (hS : shrinkS c d Y.card ≤ S) (hD : Y.card ≤ shrinkB c d * 2 ^ D)
    {draw : Fin M → Ω → Bool} (independent : iIndepFun draw P) (meas : ∀ i, Measurable (draw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, P (draw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p))
    (μbar : ℝ≥0∞) (mean : ∑ i, P (draw i ⁻¹' {true}) ≤ μbar) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) ∂P ≤
      ENNReal.ofReal (M * (c : ℝ) ^ (1 - 1 / (d : ℝ)) * logFactor c d n) *
          (μbar + (d - 1 : ℕ)) ^ (d - 1) +
        2 * n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
  set A : Fin M → Set Ω := fun i ↦ draw i ⁻¹' {true}
  have measA (i : Fin M) : MeasurableSet (A i) := meas i (measurableSet_singleton true)
  set Z : Ω → ℕ := eventCount univ A
  set W : Ω → ℕ := fun ω ↦ maxClassCrossing (fun i ↦ draw i ω) univ Y membership
  set κ : ℝ := M * (c : ℝ) ^ (1 - 1 / (d : ℝ)) * logFactor c d n
  have hκ : 0 ≤ κ := by
    have := logFactor_nonneg (c := c) hd hn
    positivity

  have pointwise : ∀ ω, ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) ≤
      ENNReal.ofReal κ * ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) + 2 * n * (W ω : ℝ≥0∞) := by
    intro ω
    have h1 := uavg_finalOrder_le ch membership c d hM hc hd hT z D hS hD (fun i => draw i ω)
    have hQ := card_repsK_topKey_le ch membership c d hT (fun i => draw i ω)
    rw [card_hit_eq_eventCount draw ω] at hQ
    have hQn : (repsK ch (topKey membership (fun i => draw i ω)) Y).card ≤ n :=
      (card_le_card (repsK_subset ch _ Y)).trans hYn
    have hZω : eventCount univ (fun i ↦ draw i ⁻¹' {true}) ω = Z ω := rfl
    rw [hZω] at hQ
    have h2 := recBound_le_of_classes (M := M) hc hd hn hQ hQn
    have h2' : recBound M c d (repsK ch (topKey membership (fun i => draw i ω)) Y).card ≤
        κ * ((Z ω : ℝ) + 1) ^ (d - 1) := by
      refine h2.trans (le_of_eq ?_)
      simp only [κ]; ring
    have hWω : maxClassCrossing (fun i ↦ draw i ω) univ Y membership = W ω := rfl
    rw [hWω] at h1
    have hY : (Y.card : ℝ) ≤ n := by exact_mod_cast hYn
    have hW0 : (0 : ℝ) ≤ W ω := by positivity
    have hYW : 2 * (Y.card : ℝ) * W ω ≤ 2 * n * W ω := by gcongr
    have hreal : uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ)) ≤
        κ * ((Z ω : ℝ) + 1) ^ (d - 1) + 2 * n * (W ω : ℝ) := by
      linarith [h1, h2', hYW]
    have e1 : ENNReal.ofReal (((Z ω : ℝ) + 1) ^ (d - 1)) = ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) := by
      rw [ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have e2 : ENNReal.ofReal (2 * n * (W ω : ℝ)) = 2 * n * (W ω : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal (uavg _) ≤ ENNReal.ofReal (κ * ((Z ω : ℝ) + 1) ^ (d - 1) + 2 * n * (W ω : ℝ)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal κ * ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) + 2 * n * (W ω : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hκ, e1, e2]
  have measZ : Measurable fun ω ↦ ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) :=
    ((measurable_from_nat.comp (measurable_eventCount univ measA)).add_const 1).pow_const _
  have measW : Measurable fun ω ↦ (W ω : ℝ≥0∞) :=
    measurable_ofDraw'' meas fun b ↦ (maxClassCrossing b univ Y membership : ℝ≥0∞)
  have moment : ∫⁻ ω, ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) ∂P ≤ (μbar + (d - 1 : ℕ)) ^ (d - 1) := by
    refine (lintegral_eventCount_add_pow_le measA (iIndepSet_hit' independent meas) (d - 1) 1).trans ?_
    refine (Finset.prod_le_pow_card (Finset.range (d - 1)) _ (μbar + ((d - 1 : ℕ) : ℝ≥0∞))
      fun a ha => ?_).trans_eq (by rw [Finset.card_range])
    have ha' : a + 1 ≤ d - 1 := Finset.mem_range.mp ha
    calc (∑ i ∈ univ, P (A i)) + 1 + (a : ℝ≥0∞) = (∑ i ∈ univ, P (A i)) + ((a + 1 : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ μbar + ((d - 1 : ℕ) : ℝ≥0∞) := add_le_add mean (by exact_mod_cast ha')
  have crossing : ∫⁻ ω, (W ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) :=
    lintegral_maxClassCrossing_le independent meas univ Y membership n hYn p pPos pLe
      (fun i _ ↦ miss i)
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal κ * ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) + 2 * n * (W ω : ℝ≥0∞)) ∂P :=
        lintegral_mono pointwise
    _ = ENNReal.ofReal κ * ∫⁻ ω, ((Z ω : ℝ≥0∞) + 1) ^ (d - 1) ∂P +
          2 * n * ∫⁻ ω, (W ω : ℝ≥0∞) ∂P := by
        rw [lintegral_add_left (measZ.const_mul _), lintegral_const_mul _ measZ,
          lintegral_const_mul _ measW]
    _ ≤ _ := by gcongr

public theorem lintegral_finalOrder_runs_le (z : Fin S → Fin M) (D : ℕ) (Y : Finset X)
    {draw : Fin M → Ω → Bool} (meas : ∀ i, Measurable (draw i)) (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (totalRuns univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) ∂P ≤
      M * P Set.univ + (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) ∂P := by
  have : Nonempty (Fin S → Fin M) := ⟨z⟩
  have pointwise : ∀ ω, ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (totalRuns univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) ≤
      (M : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) := by
    intro ω
    set π := fun t : Fin D → Fin S → Fin M =>
      finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y
    have hpt : ∀ t, (totalRuns univ membership (π t) : ℝ) ≤
        M + (1 / 2) * (orderCost univ membership (π t) : ℝ) := by
      intro t
      have h := two_mul_totalRuns_le univ membership (π t)
      rw [card_univ, Fintype.card_fin] at h
      have : (2 * (totalRuns univ membership (π t)) : ℝ) ≤
          2 * M + (orderCost univ membership (π t) : ℝ) := by exact_mod_cast h
      linarith
    have hav : uavg (fun t => (totalRuns univ membership (π t) : ℝ)) ≤
        M + (1 / 2) * uavg (fun t => (orderCost univ membership (π t) : ℝ)) := by
      calc _ ≤ uavg (fun t => (M : ℝ) + (1 / 2) * (orderCost univ membership (π t) : ℝ)) :=
            uavg_mono hpt
        _ = _ := by rw [uavg_add, uavg_const, uavg_mul_left]
    have hC0 : 0 ≤ uavg (fun t => (orderCost univ membership (π t) : ℝ)) := by
      unfold uavg; positivity
    calc ENNReal.ofReal (uavg fun t => (totalRuns univ membership (π t) : ℝ))
        ≤ ENNReal.ofReal (M + (1 / 2) * uavg (fun t => (orderCost univ membership (π t) : ℝ))) :=
          ENNReal.ofReal_le_ofReal hav
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_natCast]
          congr 2
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
  have measC : Measurable fun ω ↦ ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
      (orderCost univ membership
        (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ))) :=
    measurable_ofDraw'' meas fun b ↦ ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
      (orderCost univ membership (finalOrder ch membership c d b (extTape z t) Y) : ℝ)))
  calc _ ≤ ∫⁻ ω, ((M : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (uavg (fun t : Fin D → Fin S → Fin M =>
        (orderCost univ membership
          (finalOrder ch membership c d (fun i => draw i ω) (extTape z t) Y) : ℝ)))) ∂P :=
        lintegral_mono pointwise
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ measC]

end Expect

#print axioms finalOrder_perm
#print axioms finalOrder_respects
#print axioms uavg_finalOrder_le
#print axioms recBound_le_of_classes
#print axioms lintegral_finalOrder_cost_le
#print axioms lintegral_finalOrder_runs_le

end ImproveAudit
