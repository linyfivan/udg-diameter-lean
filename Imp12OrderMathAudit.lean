module

public import Imp12RoundBudgetAudit
public import Imp10CostAudit
public import Imp12TapeAudit
public import View74SigBridgeAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section Congr

variable {X κT κT' : Type*} [DecidableEq X] [DecidableEq κT] [DecidableEq κT']

omit [DecidableEq X] in

public theorem om_blockK_congr (κ : X → κT) (κ' : X → κT') (Y : Finset X) {r : X}
    (h : ∀ y ∈ Y, κ y = κ r ↔ κ' y = κ' r) : blockK κ Y r = blockK κ' Y r :=
  Finset.filter_congr fun y hy => h y hy

public theorem om_repsK_congr (ch : OrderChoices X) (κ : X → κT) (κ' : X → κT') (Y : Finset X)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, κ x = κ y ↔ κ' x = κ' y) : repsK ch κ Y = repsK ch κ' Y := by
  ext r
  simp only [repsK, mem_image]
  constructor
  · rintro ⟨k, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨κ' x, ⟨x, hx, rfl⟩, ?_⟩
    congr 1
    exact Finset.filter_congr fun y hy => (h y hy x hx).symm
  · rintro ⟨k, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨κ x, ⟨x, hx, rfl⟩, ?_⟩
    congr 1
    exact Finset.filter_congr fun y hy => h y hy x hx

public theorem om_recOrder_congr {M M' S : ℕ} (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (membership' : Fin M' → X → Bool) (c d : ℕ) :
    ∀ (N : ℕ) (ω : ℕ → Fin S → Fin M) (ω' : ℕ → Fin S → Fin M') (Y : Finset X), Y.card = N →
      (∀ (i : ℕ) (J : Finset (Fin S)) (x y : X),
        sampleKey membership (ω i) J x = sampleKey membership (ω i) J y ↔
          sampleKey membership' (ω' i) J x = sampleKey membership' (ω' i) J y) →
      recOrder ch membership c d ω Y = recOrder ch membership' c d ω' Y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro ω ω' Y hN h
    have hR : repsOf ch membership' (ω' 0) (levelJ S (shrinkS c d Y.card)) Y =
        repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y :=
      om_repsK_congr ch _ _ Y fun x _ y _ => (h 0 _ x y).symm
    have hB : ∀ r, blockOf membership' (ω' 0) (levelJ S (shrinkS c d Y.card)) Y r =
        blockOf membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y r :=
      fun r => om_blockK_congr _ _ Y fun y _ => (h 0 _ y r).symm
    conv_rhs => rw [recOrder]
    conv_lhs => rw [recOrder]
    simp only [hR, hB]
    split_ifs with h1 h2
    · rfl
    · congr 1
      exact ih _ (hN ▸ h2) _ _ _ rfl fun i J x y => h (i + 1) J x y
    · rfl

variable {M M' S : ℕ}

omit [DecidableEq X] in

public theorem om_sampleKey_map (membership : Fin M → X → Bool) (e : Fin M' ≃ Fin M)
    (σ : Fin S → Fin M') (J : Finset (Fin S)) (x : X) :
    (sampleKey (fun k => membership (e k)) σ J x).map e.toEmbedding =
      sampleKey membership (fun j => e (σ j)) J x := by
  ext i
  simp only [sampleKey, mem_map, mem_filter, mem_image, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k, ⟨⟨j, hj, rfl⟩, hm⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, hm⟩
  · rintro ⟨⟨j, hj, rfl⟩, hm⟩
    exact ⟨σ j, ⟨⟨j, hj, rfl⟩, hm⟩, rfl⟩

omit [DecidableEq X] in
public theorem om_sampleKey_reindex_iff (membership : Fin M → X → Bool) (e : Fin M' ≃ Fin M)
    (σ : Fin S → Fin M') (J : Finset (Fin S)) (x y : X) :
    sampleKey (fun k => membership (e k)) σ J x = sampleKey (fun k => membership (e k)) σ J y ↔
      sampleKey membership (fun j => e (σ j)) J x = sampleKey membership (fun j => e (σ j)) J y := by
  rw [← om_sampleKey_map, ← om_sampleKey_map, Finset.map_inj]

omit [DecidableEq X] in

public theorem om_topKey_map (membership : Fin M → X → Bool) (e : Fin M' ≃ Fin M)
    (b : Fin M' → Bool) (x : X) :
    (topKey (fun k => membership (e k)) b x).map e.toEmbedding =
      topKey membership (fun i => b (e.symm i)) x := by
  ext i
  simp only [topKey, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k, ⟨hb, hm⟩, rfl⟩
    simp [hb, hm]
  · rintro ⟨hb, hm⟩
    exact ⟨e.symm i, ⟨hb, by simpa using hm⟩, by simp⟩

public theorem om_finalOrder_reindex (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (e : Fin M' ≃ Fin M) (c d : ℕ) (b : Fin M' → Bool) (ω : ℕ → Fin S → Fin M') (Y : Finset X) :
    finalOrder ch (fun k => membership (e k)) c d b ω Y =
      finalOrder ch membership c d (fun i => b (e.symm i)) (fun i j => e (ω i j)) Y := by
  have hk : ∀ x y, topKey (fun k => membership (e k)) b x = topKey (fun k => membership (e k)) b y ↔
      topKey membership (fun i => b (e.symm i)) x = topKey membership (fun i => b (e.symm i)) y := by
    intro x y
    rw [← om_topKey_map, ← om_topKey_map, Finset.map_inj]
  unfold finalOrder
  rw [om_repsK_congr ch _ _ Y (fun x _ y _ => hk x y),
    om_recOrder_congr ch (fun k => membership (e k)) membership c d _ ω (fun i j => e (ω i j)) _ rfl
      (fun i J x y => om_sampleKey_reindex_iff membership e (ω i) J x y)]
  congr 1
  funext r
  rw [om_blockK_congr _ _ Y (fun y _ => hk y r)]

end Congr

section ViewNumbering

@[expose] public def omViewSlots (σ : ℕ) (v : RoundPathView) : List (Fin (2 * σ + 1)) :=
  (List.finRange (2 * σ + 1)).filter fun s ↦ decide (slotFamily σ s ∈ v.families)

@[expose] public def omViewList (σ n : ℕ) (v : RoundPathView) : List (Fin ((2 * σ + 1) * n)) :=
  (omViewSlots σ v).flatMap fun s ↦ (List.finRange n).map fun c ↦ finProdFinEquiv (s, c)

public theorem omViewSlots_mem_iff (σ : ℕ) (v : RoundPathView) (s : Fin (2 * σ + 1)) :
    s ∈ omViewSlots σ v ↔ slotFamily σ s ∈ v.families := by
  simp [omViewSlots]

public theorem omViewSlots_nodup (σ : ℕ) (v : RoundPathView) : (omViewSlots σ v).Nodup :=
  (List.nodup_finRange _).filter _

public theorem omViewList_mem_iff (σ n : ℕ) (v : RoundPathView) (i : Fin ((2 * σ + 1) * n)) :
    i ∈ omViewList σ n v ↔ i ∈ viewRows (roundTag σ n) v := by
  simp only [omViewList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    omViewSlots_mem_iff, viewRows, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨s, hs, c, rfl⟩
    rw [roundTag_local]; exact hs
  · intro h
    refine ⟨(finProdFinEquiv.symm i).1, ?_, (finProdFinEquiv.symm i).2,
      by rw [Prod.mk.eta, Equiv.apply_symm_apply]⟩
    have := roundTag_local σ n (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
    rw [← this]; exact h

public theorem omViewList_nodup (σ n : ℕ) (v : RoundPathView) : (omViewList σ n v).Nodup := by
  unfold omViewList
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => (List.nodup_finRange n).map fun c c' h => ?_, ?_⟩
  · have := congrArg Prod.snd (finProdFinEquiv.injective h)
    exact this
  · refine (omViewSlots_nodup σ v).imp fun {s s'} hne => ?_
    simp only [Function.onFun]
    intro x ha hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨c', -, h⟩ := List.mem_map.mp hb
    exact hne (congrArg Prod.fst (finProdFinEquiv.injective h)).symm

public theorem omViewList_toFinset (σ n : ℕ) (v : RoundPathView) :
    (omViewList σ n v).toFinset = viewRows (roundTag σ n) v := by
  ext i
  rw [List.mem_toFinset, omViewList_mem_iff]

public theorem omViewList_length (σ n : ℕ) (v : RoundPathView) :
    (omViewList σ n v).length = (viewRows (roundTag σ n) v).card := by
  rw [← omViewList_toFinset, List.toFinset_card_of_nodup (omViewList_nodup σ n v)]

public theorem omViewRows_card (σ n : ℕ) (v : RoundPathView) :
    (viewRows (roundTag σ n) v).card = (omViewSlots σ v).length * n := by
  rw [← omViewList_length, omViewList, List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]

@[expose] public def omViewIdx (σ n : ℕ) (v : RoundPathView)
    (k : Fin (viewRows (roundTag σ n) v).card) : Fin ((2 * σ + 1) * n) :=
  (omViewList σ n v)[k.val]'(by rw [omViewList_length]; exact k.isLt)

public theorem omViewIdx_mem (σ n : ℕ) (v : RoundPathView)
    (k : Fin (viewRows (roundTag σ n) v).card) : omViewIdx σ n v k ∈ viewRows (roundTag σ n) v :=
  (omViewList_mem_iff σ n v _).mp (List.getElem_mem _)

public theorem omViewIdx_injective (σ n : ℕ) (v : RoundPathView) :
    Function.Injective (omViewIdx σ n v) := fun _ _ h =>
  Fin.ext ((omViewList_nodup σ n v).getElem_inj_iff.mp h)

private theorem getElem_flatMap_const {α β : Type*} (f : α → List β) (n : ℕ)
    (hf : ∀ a, (f a).length = n) :
    ∀ (l : List α) (k : ℕ) (hk : k < (l.flatMap f).length),
      ∃ (h1 : k / n < l.length) (h2 : k % n < (f l[k / n]).length),
        (l.flatMap f)[k] = (f l[k / n])[k % n]
  | [], k, hk => by simp at hk
  | a :: l, k, hk => by
    have hlen : (List.flatMap f (a :: l)).length = n + (l.flatMap f).length := by
      simp [List.flatMap_cons, hf]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso
        have : (l.flatMap f).length = 0 := by
          rw [List.length_flatMap]; simp [hf, h0]
        omega
      · exact h0
    by_cases hkn : k < n
    · have hdiv : k / n = 0 := Nat.div_eq_of_lt hkn
      have hmod : k % n = k := Nat.mod_eq_of_lt hkn
      refine ⟨by simp [hdiv], by simp [hdiv, hmod, hf, hkn], ?_⟩
      simp only [List.flatMap_cons]
      rw [List.getElem_append_left (by rw [hf]; exact hkn)]
      simp [hdiv, hmod]
    · have hk' : k - n < (l.flatMap f).length := by omega
      obtain ⟨h1, h2, he⟩ := getElem_flatMap_const f n hf l (k - n) hk'
      have hdiv : k / n = (k - n) / n + 1 := by
        rw [Nat.div_eq_sub_div hn (by omega)]
      have hmod : k % n = (k - n) % n := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      refine ⟨by simp [hdiv]; omega, by rw [hf]; exact Nat.mod_lt _ hn, ?_⟩
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by rw [hf]; omega)]
      simp only [hf]
      rw [he]
      simp only [hdiv, hmod, List.getElem_cons_succ]

public theorem omViewIdx_val (σ n : ℕ) (v : RoundPathView)
    (k : Fin (viewRows (roundTag σ n) v).card) :
    ∃ h : k.val / n < (omViewSlots σ v).length,
      ((omViewIdx σ n v k : Fin ((2 * σ + 1) * n)) : ℕ) =
        ((omViewSlots σ v)[k.val / n]'h : ℕ) * n + k.val % n := by
  have hk : k.val < (omViewList σ n v).length := by rw [omViewList_length]; exact k.isLt
  obtain ⟨h1, h2, he⟩ := getElem_flatMap_const
    (fun s : Fin (2 * σ + 1) ↦ (List.finRange n).map fun c ↦ (finProdFinEquiv (s, c) :
      Fin ((2 * σ + 1) * n))) n (by simp) (omViewSlots σ v) k.val hk
  refine ⟨h1, ?_⟩
  have he' : omViewIdx σ n v k = _ := he
  rw [he']
  simp only [List.getElem_map, List.getElem_finRange, finProdFinEquiv_apply_val]
  simp [Fin.cast]
  ring

@[expose] public noncomputable def omViewPerm (σ n : ℕ) (v : RoundPathView) :
    Fin (viewRows (roundTag σ n) v).card ≃ Fin (viewRows (roundTag σ n) v).card :=
  Equiv.ofBijective
    (fun k => (viewRows (roundTag σ n) v).equivFin ⟨omViewIdx σ n v k, omViewIdx_mem σ n v k⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => omViewIdx_injective σ n v (congrArg Subtype.val
        ((viewRows (roundTag σ n) v).equivFin.injective h)), rfl⟩)

public theorem omViewPerm_viewIdx (σ n : ℕ) (v : RoundPathView)
    (k : Fin (viewRows (roundTag σ n) v).card) :
    viewIdx (roundTag σ n) v (omViewPerm σ n v k) = omViewIdx σ n v k := by
  simp [viewIdx, omViewPerm]

public theorem omViewIdx_symm (σ n : ℕ) (v : RoundPathView)
    (k : Fin (viewRows (roundTag σ n) v).card) :
    omViewIdx σ n v ((omViewPerm σ n v).symm k) = viewIdx (roundTag σ n) v k := by
  rw [← omViewPerm_viewIdx, Equiv.apply_symm_apply]

variable {n : ℕ}

@[expose] public noncomputable def omViewRow (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (k : Fin (viewRows (roundTag σ n) v).card) (x : Fin n) : Bool :=
  unitRow point kind r σ (omViewIdx σ n v k) x

@[expose] public noncomputable def omViewOrder (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (ch : OrderChoices (Fin n)) {rounds S D : ℕ}
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (j : Fin rounds)
    (b : Fin (rounds * ((2 * σ + 1) * n)) → Bool)
    (tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card) : List (Fin n) :=
  finalOrder ch (omViewRow point kind r σ v) 25 8
    (fun k ↦ b (roundTableIndex j (omViewIdx σ n v k))) (extTape z tp) univ

public theorem omViewRow_eq (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (σ : ℕ)
    (v : RoundPathView) :
    omViewRow point kind r σ v = fun k => viewRow point kind r σ v (omViewPerm σ n v k) := by
  funext k x
  simp only [omViewRow, viewRow, unitRow, omViewPerm_viewIdx]

public theorem om_extTape_map {S M M' D : ℕ} (e : Fin M → Fin M') (z : Fin S → Fin M)
    (tp : Fin D → Fin S → Fin M) :
    (fun i j => e (extTape z tp i j)) = extTape (fun j => e (z j)) (fun i j => e (tp i j)) := by
  funext i j
  unfold extTape
  split_ifs <;> rfl

public theorem omViewOrder_eq (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (σ : ℕ)
    (v : RoundPathView) (ch : OrderChoices (Fin n)) {rounds S D : ℕ}
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (j : Fin rounds)
    (b : Fin (rounds * ((2 * σ + 1) * n)) → Bool)
    (tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card) :
    omViewOrder point kind r σ v ch z j b tp =
      viewOrder point kind r σ v ch (fun s => omViewPerm σ n v (z s)) j b
        (fun i s => omViewPerm σ n v (tp i s)) := by
  unfold omViewOrder viewOrder
  rw [omViewRow_eq, om_finalOrder_reindex ch (viewRow point kind r σ v) (omViewPerm σ n v),
    om_extTape_map]
  simp only [omViewIdx_symm]

public theorem om_uavg_omViewOrder (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (σ : ℕ)
    (v : RoundPathView) (ch : OrderChoices (Fin n)) {rounds S D : ℕ}
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (j : Fin rounds)
    (b : Fin (rounds * ((2 * σ + 1) * n)) → Bool) (F : List (Fin n) → ℝ) :
    uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        F (omViewOrder point kind r σ v ch z j b tp)) =
      uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        F (viewOrder point kind r σ v ch (fun s => omViewPerm σ n v (z s)) j b tp)) := by
  simp only [omViewOrder_eq]
  exact uavg_equiv (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => omViewPerm σ n v)
    (fun tp => F (viewOrder point kind r σ v ch (fun s => omViewPerm σ n v (z s)) j b tp))

public theorem om_view_expected_runs_le_runBudget {rounds σ S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (rv : ℤ) (v : RoundPathView)
    (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 n ≤ S) (hD : n ≤ shrinkB 25 8 * 2 ^ D)
    (F : Finset (Fin ((2 * σ + 1) * n))) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool)
    (e : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n)) (hinj : Set.InjOn e F)
    (hmem : ∀ i ∈ F, e i ∈ viewRows (roundTag σ n) v)
    (hrow : ∀ i ∈ F, ∀ x, row i x = unitRow point kind rv σ (e i) x) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns F row (omViewOrder point kind rv σ v ch z j (fun k ↦ raw k ω) tp) : ℝ))) ∂μ ≤
      ENNReal.ofReal (runBudget n ρ) := by
  calc _ = ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S →
          Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns F row (viewOrder point kind rv σ v ch (fun s => omViewPerm σ n v (z s)) j
          (fun k ↦ raw k ω) tp) : ℝ))) ∂μ :=
        lintegral_congr fun ω => by
          rw [om_uavg_omViewOrder point kind rv σ v ch z j _ (fun π => (totalRuns F row π : ℝ))]
    _ ≤ _ := view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss j point kind rv v ch
        hM hn _ D hS hD F row e hinj hmem hrow

public theorem om_view_family_expected_runs_le_runBudget {rounds σ S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (v : RoundPathView)
    (f : RoundRowFamily) (hf : f ∈ v.families) (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 n ≤ S) (hD : n ≤ shrinkB 25 8 * 2 ^ D) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns (famRows σ n f) (unitRow point kind r σ)
          (omViewOrder point kind r σ v ch z j (fun k ↦ raw k ω) tp) : ℝ))) ∂μ ≤
      ENNReal.ofReal (runBudget n ρ) :=
  om_view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss j point kind r v ch hM hn z
    D hS hD (famRows σ n f) _ id (Set.injOn_id _) (fun _ hi => famRows_subset_viewRows σ hf hi)
    (fun _ _ _ => rfl)

end ViewNumbering

section StableSort

variable {X : Type*} [DecidableEq X] [LinearOrder X]

@[expose] public def omChoices (x0 : X) : OrderChoices X where
  arrange Y := Y.sort (· ≤ ·)
  arrange_nodup Y := Y.sort_nodup _
  arrange_toFinset Y := Y.sort_toFinset _
  pick C := if h : C.Nonempty then C.min' h else x0
  pick_mem C h := by simp only [h, ↓reduceDIte]; exact C.min'_mem h

public theorem omChoices_arrange (x0 : X) (Y : Finset X) :
    (omChoices x0).arrange Y = Y.sort (· ≤ ·) := rfl

public theorem omChoices_pick (x0 : X) {C : Finset X} (h : C.Nonempty) :
    (omChoices x0).pick C = C.min' h := by
  simp only [omChoices, h, ↓reduceDIte]

omit [DecidableEq X] in
public theorem om_sort_lt (Y : Finset X) : (Y.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Y.pairwise_sort (· ≤ ·)).and (Y.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

@[expose] public def omLabelLt (lab : X → ℕ) (a b : X) : Prop :=
  lab a < lab b ∨ (lab a = lab b ∧ a < b)

@[expose] public def omRepsByLabel (x0 : X) (lab : X → ℕ) (Y : Finset X) : List X :=
  ((Y.image lab).sort (· ≤ ·)).map fun ℓ ↦ (omChoices x0).pick (Y.filter fun y ↦ lab y = ℓ)

@[expose] public def omRank (x0 : X) (Y : Finset X) (ord : List ℕ) : List X :=
  ord.map fun j ↦ (Y.sort (· ≤ ·)).getD j x0

@[expose] public def omStart (lab : X → ℕ) (rk : List X) (x : X) : ℕ :=
  rk.findIdx fun y ↦ decide (lab y = lab x)

private theorem om_pick_label (x0 : X) (lab : X → ℕ) (Y : Finset X) {ℓ : ℕ}
    (hℓ : ℓ ∈ Y.image lab) :
    (omChoices x0).pick (Y.filter fun y ↦ lab y = ℓ) ∈ Y ∧
      lab ((omChoices x0).pick (Y.filter fun y ↦ lab y = ℓ)) = ℓ := by
  obtain ⟨x, hx, hxl⟩ := mem_image.mp hℓ
  have hne : (Y.filter fun y ↦ lab y = ℓ).Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxl⟩⟩
  exact mem_filter.mp ((omChoices x0).pick_mem _ hne)

public theorem omRepsByLabel_spec (x0 : X) (lab : X → ℕ) (Y : Finset X) :
    (omRepsByLabel x0 lab Y).Nodup ∧
      (omRepsByLabel x0 lab Y).toFinset = repsK (omChoices x0) lab Y := by
  refine ⟨?_, ?_⟩
  · refine List.Nodup.map_on ?_ ((Y.image lab).sort_nodup _)
    intro ℓ hℓ ℓ' hℓ' h
    have h1 := (om_pick_label x0 lab Y ((Finset.mem_sort _).mp hℓ)).2
    have h2 := (om_pick_label x0 lab Y ((Finset.mem_sort _).mp hℓ')).2
    rw [← h1, ← h2, h]
  · ext r
    simp only [omRepsByLabel, repsK, List.mem_toFinset, List.mem_map, Finset.mem_sort,
      Finset.mem_image]

omit [DecidableEq X] [LinearOrder X] in
public theorem om_map_getD_range {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun j ↦ l.getD j d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

public theorem om_rank_eq (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ} {ord : List ℕ}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) :
    omRank x0 Y ord =
      (omRepsByLabel x0 lab Y).flatMap fun r ↦ (omChoices x0).arrange (blockK lab Y r) := by
  have hLlen : (Y.sort (· ≤ ·)).length = Y.card := Finset.length_sort _
  have hRHS := permK_expand (omChoices x0) lab Y _ (omRepsByLabel_spec x0 lab Y)
  refine List.Perm.eq_of_pairwise (le := omLabelLt lab) ?_ ?_ ?_ ?_
  · intro a b _ _ hab hba
    unfold omLabelLt at hab hba
    rcases hab with h | ⟨h1, h2⟩ <;> rcases hba with h' | ⟨h1', h2'⟩
    · omega
    · omega
    · omega
    · exact absurd (h2.trans h2') (lt_irrefl a)
  · unfold omRank
    rw [List.pairwise_map]
    refine hord.2.imp_of_mem fun {i j} hi hj hij => ?_
    have hiK : i < Y.card := List.mem_range.mp (hord.1.mem_iff.mp hi)
    have hjK : j < Y.card := List.mem_range.mp (hord.1.mem_iff.mp hj)
    have ki := hkey i hiK
    have kj := hkey j hjK
    unfold StableBefore at hij
    unfold omLabelLt
    rcases hij with h | ⟨h1, h2⟩
    · left; rw [← ki, ← kj]; exact h
    · right
      refine ⟨by rw [← ki, ← kj, h1], ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.pairwise_iff_getElem.mp (om_sort_lt Y) i j (by omega) (by omega) h2
  · rw [List.pairwise_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [omChoices_arrange]
      refine (om_sort_lt _).imp_of_mem fun {a b} ha hb hab => Or.inr ⟨?_, hab⟩
      have ha' := (mem_filter.mp ((Finset.mem_sort _).mp ha)).2
      have hb' := (mem_filter.mp ((Finset.mem_sort _).mp hb)).2
      rw [ha', hb']
    · unfold omRepsByLabel
      rw [List.pairwise_map]
      refine (om_sort_lt _).imp_of_mem fun {ℓ ℓ'} hℓ hℓ' hlt => ?_
      intro a ha b hb
      left
      have p1 := om_pick_label x0 lab Y ((Finset.mem_sort _).mp hℓ)
      have p2 := om_pick_label x0 lab Y ((Finset.mem_sort _).mp hℓ')
      have ha' := (mem_filter.mp ((Finset.mem_sort _).mp ha)).2
      have hb' := (mem_filter.mp ((Finset.mem_sort _).mp hb)).2
      rw [ha', hb', p1.2, p2.2]
      exact hlt
  · have h1 : (omRank x0 Y ord).Perm (Y.sort (· ≤ ·)) := by
      unfold omRank
      refine (hord.1.map (fun j ↦ (Y.sort (· ≤ ·)).getD j x0)).trans ?_
      rw [← hLlen, om_map_getD_range]
    refine h1.trans (List.perm_of_nodup_nodup_toFinset_eq (Y.sort_nodup _) hRHS.1 ?_)
    rw [Finset.sort_toFinset, hRHS.2]

public theorem om_mem_rank (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ} {ord : List ℕ}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) (x : X) : x ∈ omRank x0 Y ord ↔ x ∈ Y := by
  rw [om_rank_eq x0 lab Y hkey hord, ← List.mem_toFinset,
    (permK_expand (omChoices x0) lab Y _ (omRepsByLabel_spec x0 lab Y)).2]

public theorem om_rank_run (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ} {ord : List ℕ}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {x : X} (hx : x ∈ Y) :
    ∃ A B : List X, omRank x0 Y ord = A ++ (blockK lab Y x).sort (· ≤ ·) ++ B ∧
      (∀ y ∈ A ++ B, lab y ≠ lab x) ∧ omStart lab (omRank x0 Y ord) x = A.length := by
  obtain ⟨A, B, hAB, hne⟩ :=
    expandK_respects (omChoices x0) lab Y _ (omRepsByLabel_spec x0 lab Y) hx
  rw [← om_rank_eq x0 lab Y hkey hord] at hAB
  refine ⟨A, B, hAB, hne, ?_⟩
  unfold omStart
  rw [hAB, List.append_assoc, List.findIdx_append]
  have hA : List.findIdx (fun y => decide (lab y = lab x)) A = A.length :=
    List.findIdx_eq_length.mpr fun y hy => by simpa using hne y (List.mem_append_left _ hy)
  rw [hA]
  simp only [lt_self_iff_false, ↓reduceIte]
  have hxs : x ∈ (blockK lab Y x).sort (· ≤ ·) := (Finset.mem_sort _).mpr (mem_filter.mpr ⟨hx, rfl⟩)
  obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxs)
  have hy : lab y = lab x := by
    have : y ∈ (blockK lab Y x).sort (· ≤ ·) := by rw [hyl]; exact List.mem_cons_self
    exact (mem_filter.mp ((Finset.mem_sort _).mp this)).2
  change List.findIdx _ ((blockK lab Y x).sort (· ≤ ·) ++ B) + _ = _
  rw [hyl, List.cons_append, List.findIdx_cons]
  simp [hy]

public theorem om_rank_slice (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ} {ord : List ℕ}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {x : X} (hx : x ∈ Y) :
    ((ord.drop (omStart lab (omRank x0 Y ord) x)).take (blockK lab Y x).card).map
        (fun j ↦ (Y.sort (· ≤ ·)).getD j x0) = (blockK lab Y x).sort (· ≤ ·) := by
  obtain ⟨A, B, h, -, hs⟩ := om_rank_run x0 lab Y hkey hord hx
  rw [List.map_take, List.map_drop]
  change ((omRank x0 Y ord).drop _).take _ = _
  rw [hs, h, List.append_assoc, List.drop_left, ← Finset.length_sort (· ≤ ·), List.take_left]

public theorem om_rank_start (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ} {ord : List ℕ}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {x : X} (hx : x ∈ Y) :
    (omRank x0 Y ord)[omStart lab (omRank x0 Y ord) x]? =
      some ((omChoices x0).pick (blockK lab Y x)) := by
  obtain ⟨A, B, h, -, hs⟩ := om_rank_run x0 lab Y hkey hord hx
  have hne : (blockK lab Y x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have h0 : 0 < ((blockK lab Y x).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact hne.card_pos
  rw [hs, h, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_append_left h0, List.getElem?_eq_getElem h0, omChoices_pick x0 hne,
    Finset.min'_eq_sorted_zero]

public theorem om_firstOfRun_iff (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ}
    {ord : List ℕ} (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) (r : ℕ) (hr : r < (omRank x0 Y ord).length) :
    (r = 0 ∨ lab (omRank x0 Y ord)[r - 1] ≠ lab (omRank x0 Y ord)[r]) ↔
      (omRank x0 Y ord)[r] ∈ repsK (omChoices x0) lab Y := by
  set rk := omRank x0 Y ord with hrk
  set x := rk[r] with hxdef
  have hx : x ∈ Y := (om_mem_rank x0 lab Y hkey hord x).mp (List.getElem_mem hr)
  obtain ⟨A, B, h, hne, -⟩ := om_rank_run x0 lab Y hkey hord hx
  rw [← hrk] at h
  set Bs := (blockK lab Y x).sort (· ≤ ·) with hBs
  have hBnd : Bs.Nodup := Finset.sort_nodup _ _
  have hlen : rk.length = A.length + Bs.length + B.length := by rw [h]; simp; omega
  have hBlab : ∀ y ∈ Bs, lab y = lab x := fun y hy => (mem_filter.mp ((Finset.mem_sort _).mp hy)).2

  have hlo : A.length ≤ r := by
    by_contra hlt0
    have hlt : r < A.length := by omega
    have e : rk[r] = A[r] := by
      rw [List.getElem_of_eq h, List.getElem_append_left (by simp; omega),
        List.getElem_append_left hlt]
    exact hne rk[r] (List.mem_append_left _ (by rw [e]; exact List.getElem_mem hlt)) rfl
  have hhi : r < A.length + Bs.length := by
    by_contra hge0
    have hge : A.length + Bs.length ≤ r := by omega
    have hb : r - (A.length + Bs.length) < B.length := by omega
    have e : rk[r] = B[r - (A.length + Bs.length)] := by
      rw [List.getElem_of_eq h, List.getElem_append_right (by simp; omega)]
      simp
    exact hne rk[r] (List.mem_append_right _ (by rw [e]; exact List.getElem_mem hb)) rfl
  have hrB : ∀ i (hi1 : A.length ≤ i) (hi2 : i < A.length + Bs.length),
      ∃ h' : i < rk.length, rk[i] = Bs[i - A.length] := by
    intro i hi1 hi2
    refine ⟨by omega, ?_⟩
    rw [List.getElem_of_eq h, List.getElem_append_left (by simp; omega),
      List.getElem_append_right hi1]
  have hne' : (blockK lab Y x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hB0 : 0 < Bs.length := by rw [hBs, Finset.length_sort]; exact hne'.card_pos
  have hpick : (omChoices x0).pick (blockK lab Y x) = Bs[0] := by
    rw [omChoices_pick x0 hne', Finset.min'_eq_sorted_zero]
  have hrepx : (omChoices x0).pick (blockK lab Y x) ∈ repsK (omChoices x0) lab Y :=
    mem_image.mpr ⟨lab x, mem_image_of_mem _ hx, rfl⟩
  rcases Nat.eq_or_lt_of_le hlo with heq | hgt
  ·
    obtain ⟨_, e⟩ := hrB r hlo hhi
    have hxB : x = Bs[0] := by
      have : r - A.length = 0 := by omega
      exact e.trans (by simp only [this])
    constructor
    · intro _
      rw [hxB, ← hpick]
      exact hrepx
    · intro _
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exact Or.inl h0
      · right
        have hA : r - 1 < A.length := by omega
        have e' : rk[r - 1] = A[r - 1] := by
          rw [List.getElem_of_eq h, List.getElem_append_left (by simp; omega),
            List.getElem_append_left hA]
        show lab rk[r - 1] ≠ lab x
        rw [e']
        exact hne _ (List.mem_append_left _ (List.getElem_mem hA))
  ·
    have hr0 : r ≠ 0 := by omega
    obtain ⟨_, e⟩ := hrB r hlo hhi
    obtain ⟨hr1, e1⟩ := hrB (r - 1) (by omega) (by omega)
    constructor
    · rintro (h0 | hl)
      · exact absurd h0 hr0
      · exfalso
        apply hl
        show lab rk[r - 1] = lab x
        rw [e1]
        exact hBlab _ (List.getElem_mem _)
    · intro hmem
      exfalso
      have hsp : (omChoices x0).pick (blockK lab Y x) = x := (repsK_spec (omChoices x0) lab Y hmem).2
      rw [hpick] at hsp
      have h2 : Bs[0] = Bs[r - A.length] := hsp.trans e
      have := (hBnd.getElem_inj_iff).mp h2
      omega

public theorem om_compact (x0 : X) (lab : X → ℕ) (Y : Finset X) :
    (Y.sort (· ≤ ·)).filter (fun y ↦ decide (y ∈ repsK (omChoices x0) lab Y)) =
      (repsK (omChoices x0) lab Y).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := (· < ·))
  · intro a b _ _ h1 h2
    exact absurd (h1.trans h2) (lt_irrefl a)
  · exact (om_sort_lt Y).filter _
  · exact om_sort_lt _
  · apply List.perm_of_nodup_nodup_toFinset_eq ((Y.sort_nodup _).filter _) (Finset.sort_nodup _ _)
    ext y
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨repsK_subset _ _ _ h, h⟩⟩

public theorem om_expand_positions (x0 : X) (lab : X → ℕ) (Y : Finset X) {key : ℕ → ℕ}
    {ord : List ℕ} (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) (blk : ℕ → ℕ × ℕ)
    (hblk : ∀ q < (repsK (omChoices x0) lab Y).card,
      blk q = (omStart lab (omRank x0 Y ord)
          (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0),
        (blockK lab Y (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)).card))
    (τ : List ℕ) (hτ : ∀ q ∈ τ, q < (repsK (omChoices x0) lab Y).card) :
    (τ.flatMap fun q ↦ (ord.drop (blk q).1).take (blk q).2).map
        (fun j ↦ (Y.sort (· ≤ ·)).getD j x0) =
      (τ.map fun q ↦ ((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0).flatMap
        fun r ↦ (omChoices x0).arrange (blockK lab Y r) := by
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro q hq
  have hq' := hτ q hq
  have hlen : q < ((repsK (omChoices x0) lab Y).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact hq'
  have hmem : ((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0 ∈ Y := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact repsK_subset _ _ _ ((Finset.mem_sort _).mp (List.getElem_mem hlen))
  rw [hblk q hq', omChoices_arrange]
  exact om_rank_slice x0 lab Y hkey hord hmem

end StableSort

section Erratum

private theorem om_recOrder_small {X : Type*} [DecidableEq X] {M S : ℕ} (ch : OrderChoices X)
    (m : Fin M → X → Bool) (c d : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    (h : Y.card ≤ shrinkB c d) : recOrder ch m c d ω Y = ch.arrange Y := by
  rw [recOrder]; simp [h]

@[expose] public def omCexRow : Fin 3 → Fin 3 → Bool := fun k x => decide (k = 0 ∧ x = 1)

public theorem om_design_L3_literal_false :
    ¬ ∀ (e : Fin 3 ≃ Fin 3) (m : Fin 3 → Fin 3 → Bool) (b : Fin 3 → Bool)
        (ω : ℕ → Fin 1 → Fin 3),
      finalOrder (omChoices (0 : Fin 3)) (fun k => m (e k)) 25 8 (fun k => b (e.symm k)) ω univ =
        finalOrder (omChoices (0 : Fin 3)) m 25 8 b (fun i j => e (ω i j)) univ := by
  intro h
  have hB : ∀ Y : Finset (Fin 3), Y.card ≤ shrinkB 25 8 := fun Y => by
    have := Y.card_le_univ
    simp only [Fintype.card_fin] at this
    rw [shrinkB_25_8]
    omega
  have H := h (finRotate 3) omCexRow (fun k => decide (k = 0)) (fun _ _ => 0)

  have hL : finalOrder (omChoices (0 : Fin 3)) (fun k => omCexRow (finRotate 3 k)) 25 8
      (fun k => decide ((finRotate 3).symm k = 0)) (fun _ _ => (0 : Fin 3) : ℕ → Fin 1 → Fin 3) univ =
        [0, 1, 2] := by
    unfold finalOrder
    rw [om_recOrder_small _ _ _ _ _ _ (hB _)]
    have h1 : repsK (omChoices (0 : Fin 3))
        (topKey (fun k => omCexRow (finRotate 3 k)) (fun k => decide ((finRotate 3).symm k = 0)))
        univ = {0} := by decide
    have h2 : blockK (topKey (fun k => omCexRow (finRotate 3 k))
        (fun k => decide ((finRotate 3).symm k = 0))) univ 0 = univ := by decide
    rw [h1, omChoices_arrange, Finset.sort_singleton, List.flatMap_singleton, h2,
      omChoices_arrange, Fin.sort_univ]
    decide

  obtain ⟨A, B, hAB, -⟩ := finalOrder_respects (omChoices (0 : Fin 3)) omCexRow 25 8
    (fun k => decide (k = 0)) (fun i j => (finRotate 3) ((fun _ _ => (0 : Fin 3)) i j)) univ
    (mem_univ (0 : Fin 3))
  have h3 : blockK (topKey omCexRow (fun k => decide (k = 0))) univ 0 = [0, 2].toFinset := by
    decide
  have h4 : (omChoices (0 : Fin 3)).arrange (blockK (topKey omCexRow (fun k => decide (k = 0)))
      univ 0) = [0, 2] := by
    rw [h3, omChoices_arrange]
    exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
  rw [h4] at hAB
  rw [hL] at H
  have hAB' : ([0, 1, 2] : List (Fin 3)) = A ++ [0, 2] ++ B := by rw [H]; exact hAB
  have hinf : ([0, 2] : List (Fin 3)) <:+: [0, 1, 2] := ⟨A, B, hAB'.symm⟩
  exact absurd hinf (by decide)

end Erratum

section Labels

variable {n M S : ℕ}

@[expose] public def omLevelRows (membership : Fin M → Fin n → Bool) (σ : Fin S → Fin M) (s : ℕ) :
    List (Fin n → Bool) :=
  ((List.finRange S).filter fun j ↦ decide (j.val < s)).map fun j ↦ membership (σ j)

public theorem omLevelRows_mem_iff (membership : Fin M → Fin n → Bool) (σ : Fin S → Fin M) (s : ℕ)
    (r : Fin n → Bool) :
    r ∈ omLevelRows membership σ s ↔ ∃ j : Fin S, j.val < s ∧ r = membership (σ j) := by
  simp only [omLevelRows, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

public theorem om_levelLabels_iff (membership : Fin M → Fin n → Bool) (σ : Fin S → Fin M)
    (s : ℕ) (rows : List (Fin n → Bool))
    (hrows : ∀ r, r ∈ rows ↔ ∃ j : Fin S, j.val < s ∧ r = membership (σ j)) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      sampleKey membership σ (levelJ S s) x = sampleKey membership σ (levelJ S s) y := by
  rw [refineMembershipRows_zero_eq_iff, sampleKey_eq_iff]
  unfold AgreeOn
  constructor
  · intro h j hj
    exact h _ ((hrows _).mpr ⟨j, (mem_filter.mp hj).2, rfl⟩)
  · intro h r hr
    obtain ⟨j, hj, rfl⟩ := (hrows r).mp hr
    exact h j (mem_filter.mpr ⟨mem_univ _, hj⟩)

public theorem om_topLabels_iff (membership : Fin M → Fin n → Bool) (b : Fin M → Bool)
    (rows : List (Fin n → Bool)) (hrows : ∀ r, r ∈ rows ↔ ∃ i, b i = true ∧ r = membership i)
    (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      topKey membership b x = topKey membership b y := by
  rw [refineMembershipRows_zero_eq_iff]
  constructor
  · intro h
    ext i
    simp only [topKey, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hb, hm⟩
      exact ⟨hb, by rw [← h _ ((hrows _).mpr ⟨i, hb, rfl⟩)]; exact hm⟩
    · rintro ⟨hb, hm⟩
      exact ⟨hb, by rw [h _ ((hrows _).mpr ⟨i, hb, rfl⟩)]; exact hm⟩
  · intro h r hr
    obtain ⟨i, hb, rfl⟩ := (hrows r).mp hr
    have hm := congrArg (fun t => i ∈ t) h
    simp only [topKey, mem_filter, mem_univ, true_and, hb, eq_iff_iff] at hm
    cases hx : membership i x <;> cases hy : membership i y <;> simp_all

end Labels

section LabelClasses

variable {X : Type*} [DecidableEq X] {M S : ℕ}

public theorem om_level_classes (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (σ : Fin S → Fin M) (J : Finset (Fin S)) (Y : Finset X) (lab : X → ℕ)
    (hlab : ∀ x ∈ Y, ∀ y ∈ Y,
      lab x = lab y ↔ sampleKey membership σ J x = sampleKey membership σ J y) :
    repsK ch lab Y = repsOf ch membership σ J Y ∧
      ∀ r ∈ Y, blockK lab Y r = blockOf membership σ J Y r :=
  ⟨om_repsK_congr ch _ _ Y hlab, fun _ hr => om_blockK_congr _ _ Y fun y hy => hlab y hy _ hr⟩

public theorem om_top_classes (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (b : Fin M → Bool) (Y : Finset X) (lab : X → ℕ)
    (hlab : ∀ x ∈ Y, ∀ y ∈ Y, lab x = lab y ↔ topKey membership b x = topKey membership b y) :
    repsK ch lab Y = repsK ch (topKey membership b) Y ∧
      ∀ r ∈ Y, blockK lab Y r = blockK (topKey membership b) Y r :=
  ⟨om_repsK_congr ch _ _ Y hlab, fun _ hr => om_blockK_congr _ _ Y fun y hy => hlab y hy _ hr⟩

end LabelClasses

section Loop

variable {X : Type*} [DecidableEq X] {M S : ℕ} (ch : OrderChoices X)
  (membership : Fin M → X → Bool) (c d : ℕ)

@[expose] public def omReps (ω : ℕ → Fin S → Fin M) (i : ℕ) (Y : Finset X) : Finset X :=
  repsOf ch membership (ω i) (levelJ S (shrinkS c d Y.card)) Y

@[expose] public def omActive (ω : ℕ → Fin S → Fin M) (i : ℕ) (Y : Finset X) : Bool :=
  decide (shrinkB c d < Y.card ∧ (omReps ch membership c d ω i Y).card < Y.card)

@[expose] public def omLevel (ω : ℕ → Fin S → Fin M) (Y : Finset X) : ℕ → Finset X
  | 0 => Y
  | i + 1 => if omActive ch membership c d ω i (omLevel ω Y i) then
      omReps ch membership c d ω i (omLevel ω Y i) else omLevel ω Y i

@[expose] public def omExpand (ω : ℕ → Fin S → Fin M) (Y : Finset X) (i : ℕ) (τ : List X) :
    List X :=
  τ.flatMap fun r ↦ ch.arrange (blockOf membership (ω i)
    (levelJ S (shrinkS c d (omLevel ch membership c d ω Y i).card))
    (omLevel ch membership c d ω Y i) r)

omit [DecidableEq X] in

@[expose] public def omUpLoop {α : Type*} (e : ℕ → List α → List α) : ℕ → List α → List α
  | 0, τ => τ
  | k + 1, τ => omUpLoop e k (e k τ)

omit [DecidableEq X] in
public theorem omUpLoop_succ' {α : Type*} (e : ℕ → List α → List α) :
    ∀ (k : ℕ) (τ : List α), omUpLoop e (k + 1) τ = e 0 (omUpLoop (fun i => e (i + 1)) k τ)
  | 0, _ => rfl
  | k + 1, τ => by
    show omUpLoop e (k + 1) (e (k + 1) τ) = _
    rw [omUpLoop_succ' e k (e (k + 1) τ)]
    rfl

public theorem omLevel_shift (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    (h0 : omActive ch membership c d ω 0 Y = true) :
    ∀ i, omLevel ch membership c d ω Y (i + 1) =
      omLevel ch membership c d (fun k => ω (k + 1)) (omReps ch membership c d ω 0 Y) i
  | 0 => by simp [omLevel, h0]
  | i + 1 => by
    conv_lhs => rw [omLevel]
    rw [omLevel_shift ω Y h0 i]
    conv_rhs => rw [omLevel]
    rfl

public theorem omExpand_shift (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    (h0 : omActive ch membership c d ω 0 Y = true) (i : ℕ) :
    omExpand ch membership c d ω Y (i + 1) =
      omExpand ch membership c d (fun k => ω (k + 1)) (omReps ch membership c d ω 0 Y) i := by
  funext τ
  simp only [omExpand, omLevel_shift ch membership c d ω Y h0 i]

public theorem om_upLoop_eq_recOrder :
    ∀ (L : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X),
      (∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) →
      omActive ch membership c d ω L (omLevel ch membership c d ω Y L) = false →
      omUpLoop (omExpand ch membership c d ω Y) L (ch.arrange (omLevel ch membership c d ω Y L)) =
        recOrder ch membership c d ω Y
  | 0, ω, Y, _, hL => by
    simp only [omUpLoop, omLevel]
    simp only [omLevel, omActive, omReps] at hL
    have hL' := of_decide_eq_false hL
    rw [recOrder]
    split_ifs with hB hR
    · rfl
    · exact absurd ⟨by omega, hR⟩ hL'
    · rfl
  | L + 1, ω, Y, hall, hL => by
    have h0 : omActive ch membership c d ω 0 Y = true := hall 0 (Nat.succ_pos L)
    rw [omUpLoop_succ']
    have hsh : (fun i => omExpand ch membership c d ω Y (i + 1)) =
        omExpand ch membership c d (fun k => ω (k + 1)) (omReps ch membership c d ω 0 Y) :=
      funext fun i => omExpand_shift ch membership c d ω Y h0 i
    rw [hsh, omLevel_shift ch membership c d ω Y h0 L,
      om_upLoop_eq_recOrder L (fun k => ω (k + 1)) (omReps ch membership c d ω 0 Y)
        (fun i hi => by
          rw [← omLevel_shift ch membership c d ω Y h0 i]
          exact hall (i + 1) (by omega))
        (by rw [← omLevel_shift ch membership c d ω Y h0 L]; exact hL)]
    have hact := h0
    simp only [omActive, decide_eq_true_eq] at hact
    have hR' : (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y).card < Y.card :=
      hact.2
    conv_rhs => rw [recOrder]
    simp only [show ¬ (Y.card ≤ shrinkB c d) from by omega, ↓reduceIte, hR', ↓reduceDIte]
    rfl

public theorem omLevel_card_add (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    ∀ i, (∀ j < i, omActive ch membership c d ω j (omLevel ch membership c d ω Y j) = true) →
      (omLevel ch membership c d ω Y i).card + i ≤ Y.card
  | 0, _ => by simp [omLevel]
  | i + 1, h => by
    have ih := omLevel_card_add ω Y i (fun j hj => h j (by omega))
    have hi := h i (by omega)
    have hlt := hi
    simp only [omActive, decide_eq_true_eq] at hlt
    have e : omLevel ch membership c d ω Y (i + 1) =
        omReps ch membership c d ω i (omLevel ch membership c d ω Y i) := by
      simp only [omLevel, hi, ↓reduceIte]
    rw [e]
    omega

public theorem om_exists_depth (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    ∃ L ≤ Y.card,
      (∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) ∧
      omActive ch membership c d ω L (omLevel ch membership c d ω Y L) = false := by
  have hex : ∃ i, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = false := by
    by_contra hne
    simp only [not_exists, Bool.not_eq_false] at hne
    have := omLevel_card_add ch membership c d ω Y (Y.card + 1) (fun j _ => hne j)
    omega
  refine ⟨Nat.find hex, ?_, fun i hi => ?_, Nat.find_spec hex⟩
  · have := omLevel_card_add ch membership c d ω Y (Nat.find hex) fun j hj => by
      have := Nat.find_min hex hj
      simpa using this
    omega
  · have := Nat.find_min hex hi
    simpa using this

public theorem om_depth_unique (ω : ℕ → Fin S → Fin M) (Y : Finset X) {L L' : ℕ}
    (h1 : ∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true)
    (h1' : omActive ch membership c d ω L (omLevel ch membership c d ω Y L) = false)
    (h2 : ∀ i < L', omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true)
    (h2' : omActive ch membership c d ω L' (omLevel ch membership c d ω Y L') = false) :
    L = L' := by
  rcases lt_trichotomy L L' with h | h | h
  · have := h2 L h; rw [h1'] at this; exact absurd this (by decide)
  · exact h
  · have := h1 L' h; rw [h2'] at this; exact absurd this (by decide)

public theorem om_upLoop_finalOrder (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    (L : ℕ)
    (hall : ∀ i < L, omActive ch membership c d ω i
      (omLevel ch membership c d ω (repsK ch (topKey membership b) Y) i) = true)
    (hL : omActive ch membership c d ω L
      (omLevel ch membership c d ω (repsK ch (topKey membership b) Y) L) = false) :
    (omUpLoop (omExpand ch membership c d ω (repsK ch (topKey membership b) Y)) L
        (ch.arrange (omLevel ch membership c d ω (repsK ch (topKey membership b) Y) L))).flatMap
      (fun r => ch.arrange (blockK (topKey membership b) Y r)) =
      finalOrder ch membership c d b ω Y := by
  rw [om_upLoop_eq_recOrder ch membership c d L ω _ hall hL]
  rfl

end Loop

section PosLoop

public theorem omUpLoop_map {α β : Type*} (e : ℕ → List α → List α) (e' : ℕ → List β → List β)
    (f : ℕ → α → β) (P : ℕ → List α → Prop) (K : ℕ)
    (hstep : ∀ i < K, ∀ τ, P (i + 1) τ →
      (e i τ).map (f i) = e' i (τ.map (f (i + 1))) ∧ P i (e i τ)) :
    ∀ k ≤ K, ∀ τ, P k τ → (omUpLoop e k τ).map (f 0) = omUpLoop e' k (τ.map (f k))
  | 0, _, _, _ => rfl
  | k + 1, hk, τ, hτ => by
    obtain ⟨h1, h2⟩ := hstep k (by omega) τ hτ
    show (omUpLoop e k (e k τ)).map (f 0) = omUpLoop e' k (e' k (τ.map (f (k + 1))))
    rw [← h1]
    exact omUpLoop_map e e' f P K hstep k (by omega) (e k τ) h2

variable {X : Type*} [DecidableEq X] [LinearOrder X] {M S : ℕ}
  (membership : Fin M → X → Bool) (c d : ℕ)

public theorem om_posUpLoop_eq_recOrder (x0 : X) (ω : ℕ → Fin S → Fin M) (Y : Finset X)
    (L : ℕ)
    (hall : ∀ i < L, omActive (omChoices x0) membership c d ω i
      (omLevel (omChoices x0) membership c d ω Y i) = true)
    (hL : omActive (omChoices x0) membership c d ω L
      (omLevel (omChoices x0) membership c d ω Y L) = false)
    (lab : ℕ → X → ℕ) (key : ℕ → ℕ → ℕ) (ord : ℕ → List ℕ) (blk : ℕ → ℕ → ℕ × ℕ)
    (hlab : ∀ i < L, ∀ x ∈ omLevel (omChoices x0) membership c d ω Y i,
      ∀ y ∈ omLevel (omChoices x0) membership c d ω Y i,
      lab i x = lab i y ↔
        sampleKey membership (ω i)
            (levelJ S (shrinkS c d (omLevel (omChoices x0) membership c d ω Y i).card)) x =
          sampleKey membership (ω i)
            (levelJ S (shrinkS c d (omLevel (omChoices x0) membership c d ω Y i).card)) y)
    (hkey : ∀ i < L, ∀ j < (omLevel (omChoices x0) membership c d ω Y i).card,
      key i j = lab i (((omLevel (omChoices x0) membership c d ω Y i).sort (· ≤ ·)).getD j x0))
    (hord : ∀ i < L, IsStableOrder (key i) (omLevel (omChoices x0) membership c d ω Y i).card
      (ord i))
    (hblk : ∀ i < L, ∀ q < (omLevel (omChoices x0) membership c d ω Y (i + 1)).card,
      blk i q = (omStart (lab i) (omRank x0 (omLevel (omChoices x0) membership c d ω Y i) (ord i))
          (((omLevel (omChoices x0) membership c d ω Y (i + 1)).sort (· ≤ ·)).getD q x0),
        (blockK (lab i) (omLevel (omChoices x0) membership c d ω Y i)
          (((omLevel (omChoices x0) membership c d ω Y (i + 1)).sort (· ≤ ·)).getD q x0)).card)) :
    (omUpLoop (fun i τ => τ.flatMap fun q => ((ord i).drop (blk i q).1).take (blk i q).2) L
        (List.range (omLevel (omChoices x0) membership c d ω Y L).card)).map
      (fun j => (Y.sort (· ≤ ·)).getD j x0) =
      recOrder (omChoices x0) membership c d ω Y := by
  set ch := omChoices x0
  set Yl := omLevel ch membership c d ω Y with hYl
  rw [← om_upLoop_eq_recOrder ch membership c d L ω Y hall hL]
  have hmap := omUpLoop_map
    (fun i τ => τ.flatMap fun q => ((ord i).drop (blk i q).1).take (blk i q).2)
    (omExpand ch membership c d ω Y) (fun i j => ((Yl i).sort (· ≤ ·)).getD j x0)
    (fun i τ => ∀ q ∈ τ, q < (Yl i).card) L ?_ L le_rfl
    (List.range (Yl L).card) (fun q hq => List.mem_range.mp hq)
  · have hbase : (List.range (Yl L).card).map (fun j => ((Yl L).sort (· ≤ ·)).getD j x0) =
        ch.arrange (Yl L) := by
      rw [omChoices_arrange]
      conv_lhs => rw [← Finset.length_sort (s := Yl L) (· ≤ ·)]
      exact om_map_getD_range _ _
    rw [hbase] at hmap
    exact hmap
  · intro i hi τ hτ
    have hact := hall i hi
    have hsucc : Yl (i + 1) = omReps ch membership c d ω i (Yl i) := by
      have hact' : omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true := hact
      simp only [hYl, omLevel, hact', ↓reduceIte]
    obtain ⟨hR, hB⟩ := om_level_classes ch membership (ω i)
      (levelJ S (shrinkS c d (Yl i).card)) (Yl i) (lab i) (hlab i hi)
    have hRY : repsK ch (lab i) (Yl i) = Yl (i + 1) := by rw [hR, hsucc]; rfl
    refine ⟨?_, ?_⟩
    · have h := om_expand_positions x0 (lab i) (Yl i) (hkey i hi) (hord i hi) (blk i)
        (fun q hq => by rw [hRY] at hq ⊢; exact hblk i hi q hq) τ
        (fun q hq => by rw [hRY]; exact hτ q hq)
      rw [hRY] at h
      rw [h]
      simp only [omExpand]
      apply List.flatMap_congr
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hqlt : q < ((Yl (i + 1)).sort (· ≤ ·)).length := by
        rw [Finset.length_sort]; exact hτ q hq
      have hmem : ((Yl (i + 1)).sort (· ≤ ·)).getD q x0 ∈ Yl i := by
        rw [List.getD_eq_getElem _ _ hqlt]
        have h1 : ((Yl (i + 1)).sort (· ≤ ·))[q] ∈ Yl (i + 1) :=
          (Finset.mem_sort _).mp (List.getElem_mem hqlt)
        have h2 : Yl (i + 1) ⊆ Yl i := by rw [hsucc]; exact repsOf_subset ch membership _ _ _
        exact h2 h1
      rw [hB _ hmem]
    · intro q hq
      obtain ⟨q', -, hq'⟩ := List.mem_flatMap.mp hq
      have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hq')
      exact List.mem_range.mp ((hord i hi).1.mem_iff.mp hmem)

end PosLoop

section Levels

variable {X : Type*} [DecidableEq X] {M S : ℕ} (ch : OrderChoices X)
  (membership : Fin M → X → Bool) (c d : ℕ)

public theorem omLevel_subset (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    ∀ i, omLevel ch membership c d ω Y i ⊆ Y
  | 0 => subset_refl _
  | i + 1 => by
    have ih := omLevel_subset ω Y i
    by_cases h : omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true
    · have e : omLevel ch membership c d ω Y (i + 1) =
          omReps ch membership c d ω i (omLevel ch membership c d ω Y i) := by
        simp only [omLevel, h, ↓reduceIte]
      rw [e]
      exact (repsOf_subset ch membership _ _ _).trans ih
    · have e : omLevel ch membership c d ω Y (i + 1) = omLevel ch membership c d ω Y i := by
        simp only [omLevel, h, Bool.false_eq_true, ↓reduceIte]
      rw [e]
      exact ih

public theorem om_level_halve {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (i : ℕ)
    (hi : omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) :
    2 * (omLevel ch membership c d ω Y (i + 1)).card ≤ (omLevel ch membership c d ω Y i).card := by
  have hsub := omLevel_subset ch membership c d ω Y i
  have hact := hi
  simp only [omActive, decide_eq_true_eq] at hact
  have e : omLevel ch membership c d ω Y (i + 1) =
      omReps ch membership c d ω i (omLevel ch membership c d ω Y i) := by
    simp only [omLevel, hi, ↓reduceIte]
  rw [e]
  exact recOrder_reps_two_mul_le ch membership c d hc hd hT (ω i) _ (hsub.trans hY)
    ((shrinkS_mono (card_le_card hsub)).trans hS) hact.1

public theorem om_level_card_pow_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (L : ℕ)
    (hall : ∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) :
    ∀ k ≤ L, (omLevel ch membership c d ω Y k).card * 2 ^ k ≤ Y.card
  | 0, _ => by simp [omLevel]
  | k + 1, hk => by
    have ih := om_level_card_pow_le hc hd hT ω Y hY hS L hall k (by omega)
    have h2 := om_level_halve ch membership c d hc hd hT ω Y hY hS k (hall k (by omega))
    rw [pow_succ]
    calc (omLevel ch membership c d ω Y (k + 1)).card * (2 ^ k * 2)
        = 2 * (omLevel ch membership c d ω Y (k + 1)).card * 2 ^ k := by ring
      _ ≤ (omLevel ch membership c d ω Y k).card * 2 ^ k := Nat.mul_le_mul_right _ h2
      _ ≤ Y.card := ih

public theorem om_sum_levels_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (L : ℕ)
    (hall : ∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) :
    ∑ i ∈ range (L + 1), (omLevel ch membership c d ω Y i).card ≤ 2 * Y.card := by
  have key : ∀ k ≤ L, ∑ i ∈ range (k + 1), (omLevel ch membership c d ω Y i).card +
      (omLevel ch membership c d ω Y k).card ≤ 2 * Y.card := by
    intro k
    induction k with
    | zero => intro _; simp [omLevel]; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := om_level_halve ch membership c d hc hd hT ω Y hY hS k (hall k (by omega))
      rw [sum_range_succ]
      omega
  have := key L le_rfl
  omega

public theorem om_depth_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (D : ℕ) (hD : Y.card ≤ shrinkB c d * 2 ^ D) (L : ℕ)
    (hall : ∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) :
    L ≤ D := by
  by_contra hLD
  have hDL : D < L := by omega
  have hw := om_level_card_pow_le ch membership c d hc hd hT ω Y hY hS L hall D hDL.le
  have hact := hall D hDL
  simp only [omActive, decide_eq_true_eq] at hact
  have : shrinkB c d * 2 ^ D < (omLevel ch membership c d ω Y D).card * 2 ^ D :=
    Nat.mul_lt_mul_of_pos_right hact.1 (by positivity)
  omega

public theorem om_sum_shrink_eq_recDraws :
    ∀ (L : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X),
      (∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true) →
      omActive ch membership c d ω L (omLevel ch membership c d ω Y L) = false →
      ∑ i ∈ range L, shrinkS c d (omLevel ch membership c d ω Y i).card =
        recDraws ch membership c d ω Y
  | 0, ω, Y, _, hL => by
    simp only [omLevel, omActive, omReps] at hL
    have hL' := of_decide_eq_false hL
    rw [recDraws]
    split_ifs with hB hR
    · simp
    · exact absurd ⟨by omega, hR⟩ hL'
    · simp
  | L + 1, ω, Y, hall, hL => by
    have h0 : omActive ch membership c d ω 0 Y = true := hall 0 (Nat.succ_pos L)
    rw [sum_range_succ']
    simp only [omLevel_shift ch membership c d ω Y h0]
    rw [om_sum_shrink_eq_recDraws L (fun k => ω (k + 1)) (omReps ch membership c d ω 0 Y)
        (fun i hi => by
          rw [← omLevel_shift ch membership c d ω Y h0 i]
          exact hall (i + 1) (by omega))
        (by rw [← omLevel_shift ch membership c d ω Y h0 L]; exact hL)]
    have hact := h0
    simp only [omActive, decide_eq_true_eq] at hact
    have hR' : (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y).card < Y.card :=
      hact.2
    conv_rhs => rw [recDraws]
    simp only [show ¬ (Y.card ≤ shrinkB c d) from by omega, ↓reduceIte, hR', ↓reduceDIte]
    simp only [omLevel]
    rw [Nat.add_comm]
    rfl

public theorem om_sum_shrink_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (ω : ℕ → Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (L : ℕ)
    (hall : ∀ i < L, omActive ch membership c d ω i (omLevel ch membership c d ω Y i) = true)
    (hL : omActive ch membership c d ω L (omLevel ch membership c d ω Y L) = false) :
    ((∑ i ∈ range L, shrinkS c d (omLevel ch membership c d ω Y i).card : ℕ) : ℝ) ≤
      drawBudget c d Y.card := by
  rw [om_sum_shrink_eq_recDraws ch membership c d L ω Y hall hL]
  exact recDraws_le ch membership c d hc hd hT _ ω Y rfl hY hS

end Levels

section Modulus

@[expose] public def omModFin {N M : ℕ} (hM : 0 < M) (u : Fin N) : Fin M :=
  ⟨u.val % M, Nat.mod_lt _ hM⟩

private def omModEquiv (M q : ℕ) : Fin q × Fin M ≃ Fin (M * q) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm q M))

private theorem omModEquiv_mod {M q : ℕ} (hM : 0 < M) (p : Fin q × Fin M) :
    omModFin hM (omModEquiv M q p) = p.2 := by
  apply Fin.ext
  simp only [omModFin, omModEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

public theorem om_uavg_mod {N M : ℕ} (hM : 0 < M) (hN : 0 < N) (hdvd : M ∣ N)
    (G : Fin M → ℝ) : uavg (fun u : Fin N ↦ G (omModFin hM u)) = uavg G := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hN
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [← uavg_equiv (omModEquiv M q) (fun u => G (omModFin hM u))]
  simp only [omModEquiv_mod hM]
  rw [uavg_prod]
  simp only
  rw [uavg_const]

public theorem om_uavg_mod_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} (hM : 0 < M)
    (hN : 0 < N) (hdvd : M ∣ N) (G : (ι → Fin M) → ℝ) :
    uavg (fun t : ι → Fin N ↦ G (fun i ↦ omModFin hM (t i))) = uavg G := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hN
  have : Nonempty (ι → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  let E : (ι → Fin q) × (ι → Fin M) ≃ (ι → Fin (M * q)) :=
    { toFun := fun p i => omModEquiv M q (p.1 i, p.2 i)
      invFun := fun t => (fun i => ((omModEquiv M q).symm (t i)).1,
        fun i => ((omModEquiv M q).symm (t i)).2)
      left_inv := fun p => by ext i <;> simp
      right_inv := fun t => by funext i; simp }
  rw [← uavg_equiv E (fun t => G (fun i ↦ omModFin hM (t i)))]
  have h : ∀ p : (ι → Fin q) × (ι → Fin M),
      (fun i ↦ omModFin hM (E p i)) = p.2 := fun p => funext fun i => omModEquiv_mod hM _
  simp only [h]
  rw [uavg_prod]
  simp only
  rw [uavg_const]

public theorem om_uavg_mod_tape {D S N M : ℕ} (hM : 0 < M) (hN : 0 < N) (hdvd : M ∣ N)
    (G : (Fin D → Fin S → Fin M) → ℝ) :
    uavg (fun t : Fin D → Fin S → Fin N ↦ G (fun i j ↦ omModFin hM (t i j))) = uavg G := by
  rw [← uavg_equiv (Equiv.curry (Fin D) (Fin S) (Fin N))
      (fun t : Fin D → Fin S → Fin N ↦ G (fun i j ↦ omModFin hM (t i j))),
    ← uavg_equiv (Equiv.curry (Fin D) (Fin S) (Fin M)) G]
  exact om_uavg_mod_pi hM hN hdvd (fun u => G (Equiv.curry (Fin D) (Fin S) (Fin M) u))

public theorem om_decodeTape_mod {N M : ℕ} (hM : 0 < M) (D S : ℕ) (z : Fin N) (l : List (Fin N)) :
    decodeTape D S (omModFin hM z) (l.map (omModFin hM)) =
      fun i j ↦ omModFin hM (decodeTape D S z l i j) := by
  funext i j
  simp only [decodeTape, List.getElem?_map]
  cases l[(finProdFinEquiv (i, j) : ℕ)]? <;> rfl

open UDG.Spec in

public theorem om_fullTape_mod_eq_uavg {N M b : ℕ} (hN : 0 < N) (hNb : N ≤ 2 ^ b) (hM : 0 < M)
    (hdvd : M ∣ N) (D S : ℕ) (z : Fin N) {G : (Fin D → Fin S → Fin M) → ℝ}
    (hG : ∀ t, 0 ≤ G t) :
    ∫⁻ t, (driver N b (fun l => decide (l.length < D * S)) (D * S) [] t).elim 0
        (fun p => ENNReal.ofReal (G (fun i j ↦ omModFin hM (decodeTape D S z p.1 i j))))
        ∂fairTape =
      ENNReal.ofReal (uavg G) := by
  rw [lintegral_ofReal_fullTape_eq_uavg (b := b) hN hNb D S z
    (G := fun t => G (fun i j ↦ omModFin hM (t i j))) (fun t => hG _)]
  rw [om_uavg_mod_tape hM hN hdvd G]

public theorem om_viewRows_card_dvd (σ n : ℕ) (v : RoundPathView)
    (hpos : 0 < (viewRows (roundTag σ n) v).card) :
    (viewRows (roundTag σ n) v).card ∣ 6 * n := by
  rw [omViewRows_card]
  have h3 := rc74_view_slots_le v (omViewSlots_nodup σ v) (omViewSlots_mem_iff σ v)
  have hpos' : 0 < (omViewSlots σ v).length := by
    rw [omViewRows_card] at hpos
    rcases Nat.eq_zero_or_pos (omViewSlots σ v).length with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  have h6 : (omViewSlots σ v).length ∣ 6 := by
    interval_cases (omViewSlots σ v).length <;> decide
  exact Nat.mul_dvd_mul_right h6 n

end Modulus

#print axioms om_blockK_congr
#print axioms om_repsK_congr
#print axioms om_recOrder_congr
#print axioms om_sampleKey_map
#print axioms om_sampleKey_reindex_iff
#print axioms om_topKey_map
#print axioms om_finalOrder_reindex
#print axioms omViewSlots_mem_iff
#print axioms omViewSlots_nodup
#print axioms omViewList_mem_iff
#print axioms omViewList_nodup
#print axioms omViewList_toFinset
#print axioms omViewList_length
#print axioms omViewRows_card
#print axioms omViewIdx_mem
#print axioms omViewIdx_injective
#print axioms omViewIdx_val
#print axioms omViewPerm_viewIdx
#print axioms omViewIdx_symm
#print axioms omViewRow_eq
#print axioms om_extTape_map
#print axioms omViewOrder_eq
#print axioms om_uavg_omViewOrder
#print axioms om_view_expected_runs_le_runBudget
#print axioms om_view_family_expected_runs_le_runBudget
#print axioms omChoices_arrange
#print axioms omChoices_pick
#print axioms om_sort_lt
#print axioms omRepsByLabel_spec
#print axioms om_map_getD_range
#print axioms om_rank_eq
#print axioms om_mem_rank
#print axioms om_rank_run
#print axioms om_rank_slice
#print axioms om_rank_start
#print axioms om_firstOfRun_iff
#print axioms om_compact
#print axioms om_expand_positions
#print axioms om_design_L3_literal_false
#print axioms omLevelRows_mem_iff
#print axioms om_levelLabels_iff
#print axioms om_topLabels_iff
#print axioms om_level_classes
#print axioms om_top_classes
#print axioms omUpLoop_succ'
#print axioms omLevel_shift
#print axioms omExpand_shift
#print axioms om_upLoop_eq_recOrder
#print axioms omLevel_card_add
#print axioms om_exists_depth
#print axioms om_depth_unique
#print axioms om_upLoop_finalOrder
#print axioms omUpLoop_map
#print axioms om_posUpLoop_eq_recOrder
#print axioms omLevel_subset
#print axioms om_level_halve
#print axioms om_level_card_pow_le
#print axioms om_sum_levels_le
#print axioms om_depth_le
#print axioms om_sum_shrink_eq_recDraws
#print axioms om_sum_shrink_le
#print axioms om_uavg_mod
#print axioms om_uavg_mod_pi
#print axioms om_uavg_mod_tape
#print axioms om_decodeTape_mod
#print axioms om_fullTape_mod_eq_uavg
#print axioms om_viewRows_card_dvd

end ImproveAudit
