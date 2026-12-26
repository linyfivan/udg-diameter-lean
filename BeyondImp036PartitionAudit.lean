module

public import BeyondImp033SpecAudit
public import BeyondImp033BridgeAudit
public import BeyondImp036SparseVarAudit
public import BeyondImp036DenseVarAudit
public import BeyondImp036CellGroupAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Partition

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Conv BeyondImp033Order BeyondImp036SparseVar BeyondImp036DenseVar
  BeyondImp036Dense BeyondImp036Sample BeyondImp036CellGroup BeyondImp033Q5 BeyondImp033Prev BeyondImp036Anchor

section Occupancy

variable {n : ℕ}

@[expose] public def DenseGrp (L : StaticData74 n) (D : ℕ) (g : Fin L.G) : Prop :=
  n < L.groupSize g * D ^ 2

public instance (L : StaticData74 n) (D : ℕ) : DecidablePred (DenseGrp L D) :=
  fun g => inferInstanceAs (Decidable (n < L.groupSize g * D ^ 2))

@[expose] public def denseGroups (L : StaticData74 n) (D : ℕ) : Finset (Fin L.G) :=
  univ.filter (DenseGrp L D)

public theorem sum_groupSize_le (L : StaticData74 n) (S : Finset (Fin L.G)) :
    ∑ g ∈ S, L.groupSize g ≤ n := by
  unfold StaticData74.groupSize
  rw [← card_biUnion]
  · exact (card_le_univ _).trans (by simp)
  · intro g _ g' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro v hv hv'
    simp only [mem_filter] at hv hv'
    exact hne (hv.2.symm.trans hv'.2)

public theorem card_denseGroups_lt (L : StaticData74 n) {D : ℕ} (hD : 0 < D) :
    (denseGroups L D).card < D ^ 2 := by
  have h1 : (denseGroups L D).card * (n + 1) ≤
      (∑ g ∈ denseGroups L D, L.groupSize g) * D ^ 2 := by
    rw [sum_mul, card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun g hg => ?_
    have := (mem_filter.1 hg).2
    unfold DenseGrp at this
    omega
  have h3 : (∑ g ∈ denseGroups L D, L.groupSize g) * D ^ 2 ≤ n * D ^ 2 :=
    Nat.mul_le_mul_right _ (sum_groupSize_le L _)
  have hD2 : 0 < D ^ 2 := by positivity
  by_contra hc
  push Not at hc
  have : D ^ 2 * (n + 1) ≤ n * D ^ 2 := le_trans (Nat.mul_le_mul_right _ hc) (h1.trans h3)
  nlinarith

@[expose] public def SparseCentre (L : StaticData74 n) (D : ℕ) (v : Fin n) : Prop :=
  v ∉ L.bd ∧ ¬ DenseGrp L D (L.grpOf v)

public instance (L : StaticData74 n) (D : ℕ) : DecidablePred (SparseCentre L D) :=
  fun v => inferInstanceAs (Decidable (v ∉ L.bd ∧ ¬ DenseGrp L D (L.grpOf v)))

public theorem occ_sparseCentre {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (D : ℕ) (c : ℤ × ℤ) :
    D ^ 2 * (univ.filter fun v ↦ SparseCentre L D v ∧ halfUnitCell (point v) = c).card ≤ n := by
  by_cases h : (univ.filter fun v ↦ SparseCentre L D v ∧ halfUnitCell (point v) = c).Nonempty
  · obtain ⟨s, hs⟩ := h
    simp only [mem_filter, mem_univ, true_and] at hs
    have hsub : (univ.filter fun v ↦ SparseCentre L D v ∧ halfUnitCell (point v) = c) ⊆
        univ.filter fun v ↦ L.grpOf v = L.grpOf s := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact grp_eq_of_cell hv hs.1.1 (hw.2.trans hs.2.symm)
    have hcard := card_le_card hsub
    have hsp := hs.1.2
    unfold DenseGrp at hsp
    push Not at hsp
    calc D ^ 2 * _ ≤ D ^ 2 * L.groupSize (L.grpOf s) := Nat.mul_le_mul_left _ hcard
      _ ≤ n := by rw [mul_comm]; exact hsp
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

public theorem occ_sparseCentre' {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (D : ℕ) :
    ∀ c : ℤ × ℤ, D ^ 2 * (univ.filter fun v ↦ SparseCentre L D v ∧
      halfUnitCell (point v) = c).card ≤ Fintype.card (Fin n) := by
  intro c
  rw [Fintype.card_fin]
  exact occ_sparseCentre hv D c

@[expose] public def batchOf (L : StaticData74 n) (D : ℕ) (v : Fin n) : Option (Fin L.G) :=
  if DenseGrp L D (L.grpOf v) then some (L.grpOf v) else none

public theorem batchOf_eq_some_iff {L : StaticData74 n} {D : ℕ} {v : Fin n} {g : Fin L.G} :
    batchOf L D v = some g ↔ DenseGrp L D g ∧ L.grpOf v = g := by
  unfold batchOf
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun e => ⟨e ▸ h, e⟩, fun e => e.2⟩
  · simp only [false_iff, not_and]
    intro hg e
    exact h (e ▸ hg)

public theorem batchOf_eq_none_iff {L : StaticData74 n} {D : ℕ} {v : Fin n} (hv : v ∉ L.bd) :
    batchOf L D v = none ↔ SparseCentre L D v := by
  unfold batchOf SparseCentre
  split_ifs with h <;> simp [h, hv]

variable (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ) (j t : ℕ) (p : Fin L.count)

@[expose] public noncomputable def hBatch (b : Option (Fin L.G)) : Finset (Fin n) :=
  (routeSet33 ctx L j t p .h).filter (batchOf L D · = b)

public theorem mem_hBatch {b : Option (Fin L.G)} {v : Fin n} :
    v ∈ hBatch ctx L D j t p b ↔ v ∈ routeSet33 ctx L j t p .h ∧ batchOf L D v = b := by
  unfold hBatch
  rw [mem_filter]

public theorem not_bd_of_mem_hBatch {b : Option (Fin L.G)} {v : Fin n}
    (h : v ∈ hBatch ctx L D j t p b) : v ∉ L.bd :=
  route33_not_bd ctx L j t p (c := .h) (by decide)
    ((mem_routeSet33 ctx L j t p).1 ((mem_hBatch ctx L D j t p).1 h).1).2.2

public theorem sparse_of_mem_hBatch_none {v : Fin n} (h : v ∈ hBatch ctx L D j t p none) :
    SparseCentre L D v :=
  (batchOf_eq_none_iff (not_bd_of_mem_hBatch ctx L D j t p h)).1
    ((mem_hBatch ctx L D j t p).1 h).2

public theorem mem_hBatch_some {g : Fin L.G} {v : Fin n} :
    v ∈ hBatch ctx L D j t p (some g) ↔
      v ∈ routeSet33 ctx L j t p .h ∧ DenseGrp L D g ∧ L.grpOf v = g := by
  rw [mem_hBatch, batchOf_eq_some_iff]

public theorem hBatch_partition :
    routeSet33 ctx L j t p .h =
        hBatch ctx L D j t p none ∪ (denseGroups L D).biUnion (fun g ↦ hBatch ctx L D j t p (some g)) ∧
      ∀ b b' : Option (Fin L.G), b ≠ b' → Disjoint (hBatch ctx L D j t p b) (hBatch ctx L D j t p b') := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [mem_union, mem_biUnion, mem_hBatch]
    constructor
    · intro hv
      rcases hb : batchOf L D v with _ | g
      · exact Or.inl ⟨hv, rfl⟩
      · obtain ⟨hd, -⟩ := batchOf_eq_some_iff.1 hb
        exact Or.inr ⟨g, by simp [denseGroups, hd], hv, rfl⟩
    · rintro (⟨hv, -⟩ | ⟨g, -, hv, -⟩) <;> exact hv
  · intro b b' hne
    rw [disjoint_left]
    intro v hv hv'
    exact hne (((mem_hBatch ctx L D j t p).1 hv).2.symm.trans ((mem_hBatch ctx L D j t p).1 hv').2)

public theorem sum_card_denseBatches_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hval : L.Valid point Δ)
    (Ps : Finset (Fin L.count)) :
    ∑ p ∈ Ps, ((denseGroups L D).filter fun g ↦ (hBatch ctx L D j t p (some g)).Nonempty).card ≤
      (denseGroups L D).card := by
  classical
  rw [← card_biUnion]
  · refine card_le_card fun g hg => ?_
    obtain ⟨p, -, hp⟩ := mem_biUnion.1 hg
    exact (mem_filter.1 hp).1
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨v, hv⟩ := (mem_filter.1 hg).2
    obtain ⟨w, hw⟩ := (mem_filter.1 hg').2
    have hv' := (mem_hBatch_some ctx L D j t p).1 hv
    have hw' := (mem_hBatch_some ctx L D j t p').1 hw
    have hpv := ((mem_routeSet33 ctx L j t p).1 hv'.1).1
    have hpw := ((mem_routeSet33 ctx L j t p').1 hw'.1).1
    rw [StaticData74.mem_piece] at hpv hpw
    have := ((hval.grp_spec v w).1 (hv'.2.2.trans hw'.2.2.symm)).1
    exact hne (hpv.symm.trans (this.trans hpw))

end Occupancy

section Charge

variable {n : ℕ}

public theorem sum_batches_eq {β : Type*} [DecidableEq β] (H : Finset (Fin n)) (bat : Fin n → β)
    (F : β → Fin n → ℕ) :
    ∑ b ∈ H.image bat, ∑ v ∈ H.filter (bat · = b), F b v = ∑ v ∈ H, F (bat v) v := by
  rw [← sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem bat hv) (fun v => F (bat v) v)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun v hv => ?_
  rw [(mem_filter.1 hv).2]

variable (ctx : Section74Context n) (L : StaticData74 n)
  (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (p : Fin L.count)

@[expose] public noncomputable def centreCost33 (f : RoundRowFamily) (so ta : Fin n ≃ Fin n)
    (v : Fin n) : ℕ :=
  repQ31 ctx raw j f + ch31Runs ctx L j p f so v + ch31Runs ctx L j p f ta v +
    excCount33 ctx L raw j p f v

public theorem legPieceCost33_eq_sum (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    legPieceCost33 ctx L raw j p f I so ta =
      (pieceGround74 ctx L p).card + ∑ v ∈ I, centreCost33 ctx L raw j p f so ta v := by
  unfold legPieceCost33 centreCost33
  simp only [sum_add_distrib, sum_const, smul_eq_mul]
  ring

@[expose] public def hRoute33Calls
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) (τ : ℕ)
    (H : Finset (Fin n)) (oPrev oS oH oC : Fin n ≃ Fin n) : ℕ :=
  c (.cumulative (τ - 1)) H oPrev oH + c (.typed τ) H oS oH + c (.cumulative τ) H oH oC

public theorem type33Calls_eq_hRoute33 (u : BeyondImp033Layout.Draws33 ctx) (t : Fin ctx.σ)
    (ht : 0 < (t : ℕ))
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) :
    type33Calls ctx L u j p t c =
      c .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j)
          (ordS33 ctx u j t) +
        c (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
          (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) +
        c (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y)
          (ordS33 ctx u j t) (ordC33 ctx u j t) +
        hRoute33Calls c ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
          (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) (ordH33 ctx u j t)
          (ordC33 ctx u j t) := by
  unfold type33Calls hRoute33Calls
  simp only [ht, ↓reduceIte]
  ring

@[expose] public def hRoute36Calls {β : Type*} [DecidableEq β]
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) (τ : ℕ)
    (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n)
    (oPrev oS oC : Fin n ≃ Fin n) : ℕ :=
  c (.cumulative (τ - 1)) H oPrev oPrev +
    ∑ b ∈ H.image bat,
      (c (.cumulative (τ - 1)) (H.filter (bat · = b)) oPrev (π b) +
        c (.typed τ) (H.filter (bat · = b)) oS (π b) +
        c (.cumulative τ) (H.filter (bat · = b)) (π b) oC)

public theorem hRoute36Calls_single {β : Type*} [DecidableEq β]
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) (τ : ℕ)
    {H : Finset (Fin n)} (hH : H.Nonempty) (b₀ : β) (oPrev oS oH oC : Fin n ≃ Fin n) :
    hRoute36Calls c τ H (fun _ ↦ b₀) (fun _ ↦ oH) oPrev oS oC =
      c (.cumulative (τ - 1)) H oPrev oPrev + hRoute33Calls c τ H oPrev oS oH oC := by
  unfold hRoute36Calls hRoute33Calls
  rw [Finset.image_const hH b₀, sum_singleton, filter_true_of_mem (fun _ _ => rfl)]

@[expose] public noncomputable def batchRuns (j : ℕ) {β : Type*} (τ : ℕ) (H : Finset (Fin n))
    (bat : Fin n → β) (π : β → Fin n ≃ Fin n) : ℕ :=
  ∑ v ∈ H, (ch31Runs ctx L j p (.cumulative (τ - 1)) (π (bat v)) v +
    ch31Runs ctx L j p (.typed τ) (π (bat v)) v + ch31Runs ctx L j p (.cumulative τ) (π (bat v)) v)

public theorem hRoute36Calls_legPieceCost {β : Type*} [DecidableEq β] (τ : ℕ)
    (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oPrev oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) τ H bat π oPrev oS oC =
      (1 + 3 * (H.image bat).card) * (pieceGround74 ctx L p).card +
        H.card * (2 * repQ31 ctx raw j (.cumulative (τ - 1)) + repQ31 ctx raw j (.typed τ) +
          repQ31 ctx raw j (.cumulative τ)) +
        (3 * ∑ v ∈ H, ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
          ∑ v ∈ H, ch31Runs ctx L j p (.typed τ) oS v +
          ∑ v ∈ H, ch31Runs ctx L j p (.cumulative τ) oC v) +
        ∑ v ∈ H, (2 * excCount33 ctx L raw j p (.cumulative (τ - 1)) v +
          excCount33 ctx L raw j p (.typed τ) v + excCount33 ctx L raw j p (.cumulative τ) v) +
        batchRuns ctx L p j τ H bat π := by
  unfold hRoute36Calls batchRuns
  simp only [legPieceCost33_eq_sum]
  have e : ∑ b ∈ H.image bat,
      ((pieceGround74 ctx L p).card +
          ∑ v ∈ H.filter (bat · = b),
            centreCost33 ctx L raw j p (.cumulative (τ - 1)) oPrev (π b) v +
        ((pieceGround74 ctx L p).card +
          ∑ v ∈ H.filter (bat · = b), centreCost33 ctx L raw j p (.typed τ) oS (π b) v) +
        ((pieceGround74 ctx L p).card +
          ∑ v ∈ H.filter (bat · = b), centreCost33 ctx L raw j p (.cumulative τ) (π b) oC v)) =
      3 * (H.image bat).card * (pieceGround74 ctx L p).card +
        ∑ v ∈ H, (centreCost33 ctx L raw j p (.cumulative (τ - 1)) oPrev (π (bat v)) v +
          centreCost33 ctx L raw j p (.typed τ) oS (π (bat v)) v +
          centreCost33 ctx L raw j p (.cumulative τ) (π (bat v)) oC v) := by
    rw [← sum_batches_eq H bat (fun b v ↦
      centreCost33 ctx L raw j p (.cumulative (τ - 1)) oPrev (π b) v +
        centreCost33 ctx L raw j p (.typed τ) oS (π b) v +
        centreCost33 ctx L raw j p (.cumulative τ) (π b) oC v)]
    simp only [sum_add_distrib, sum_const, smul_eq_mul]
    ring
  rw [e]
  unfold centreCost33
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  ring

public theorem hRoute36Calls_conv33Charge (cg : ℕ) {β : Type*} [DecidableEq β] (τ : ℕ)
    (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oPrev oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) τ H bat π oPrev oS oC =
      cg * (lg31 n + 1) *
        (hRoute36Calls (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) τ H bat π
            oPrev oS oC + (1 + 3 * (H.image bat).card) * (n + 1)) := by
  unfold hRoute36Calls conv33Charge
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  ring

public theorem hRoute33Calls_legPieceCost (τ : ℕ) (H : Finset (Fin n))
    (oPrev oS oH oC : Fin n ≃ Fin n) :
    hRoute33Calls (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) τ H oPrev oS oH oC =
      3 * (pieceGround74 ctx L p).card +
        H.card * (repQ31 ctx raw j (.cumulative (τ - 1)) + repQ31 ctx raw j (.typed τ) +
          repQ31 ctx raw j (.cumulative τ)) +
        (∑ v ∈ H, ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
          ∑ v ∈ H, ch31Runs ctx L j p (.typed τ) oS v +
          ∑ v ∈ H, ch31Runs ctx L j p (.cumulative τ) oC v) +
        ∑ v ∈ H, (excCount33 ctx L raw j p (.cumulative (τ - 1)) v +
          excCount33 ctx L raw j p (.typed τ) v + excCount33 ctx L raw j p (.cumulative τ) v) +
        batchRuns ctx L p j τ H (fun _ ↦ ()) (fun _ ↦ oH) := by
  unfold hRoute33Calls batchRuns
  simp only [legPieceCost33_eq_sum]
  unfold centreCost33
  simp only [sum_add_distrib, sum_const, smul_eq_mul]
  ring

end Charge

section Bridge

variable {n : ℕ}

@[expose] public def ordList (π : Fin n ≃ Fin n) : List (Fin n) := (List.finRange n).map π.symm

public theorem ordList_nodup (π : Fin n ≃ Fin n) : (ordList π).Nodup :=
  (List.nodup_finRange n).map π.symm.injective

@[expose] public noncomputable def denseMem (L : StaticData74 n) (I : Finset (Fin n))
    (i : Fin I.card) : Fin n :=
  (cs33 L I)[i.val]'(by rw [cs33_length]; exact i.isLt)

public theorem denseMem_injective (L : StaticData74 n) (I : Finset (Fin n)) :
    Function.Injective (denseMem L I) := by
  intro a b h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (cs33_nodup L I)).1 h)

public theorem denseMem_mem (L : StaticData74 n) (I : Finset (Fin n)) (i : Fin I.card) :
    denseMem L I i ∈ I :=
  (mem_cs33 L I _).1 (List.getElem_mem _)

public theorem image_denseMem (L : StaticData74 n) (I : Finset (Fin n)) :
    univ.image (denseMem L I) = I := by
  refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact denseMem_mem L I i
  · rw [card_image_of_injective _ (denseMem_injective L I), card_univ, Fintype.card_fin]

public theorem sum_denseMem {M : Type*} [AddCommMonoid M] (L : StaticData74 n)
    (I : Finset (Fin n)) (F : Fin n → M) :
    ∑ v ∈ I, F v = ∑ i : Fin I.card, F (denseMem L I i) := by
  conv_lhs => rw [← image_denseMem L I]
  rw [sum_image fun a _ b _ h => denseMem_injective L I h]

variable (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public def auxM₁ (t : Fin ctx.σ) : Set (Fin n) := {v | ctx.kind v < t.val + 1 - 1}

@[expose] public def auxM₂ (t : Fin ctx.σ) : Set (Fin n) := {v | ctx.kind v + 1 = t.val + 1}

@[expose] public noncomputable def hAll (j τ : ℕ) (Ps : Finset (Fin L.count)) : Finset (Fin n) :=
  Ps.biUnion fun p ↦ routeSet33 ctx L j τ p .h

@[expose] public noncomputable def denseSet (j τ : ℕ) (Ps : Finset (Fin L.count))
    (g : Fin L.G) : Finset (Fin n) :=
  (hAll ctx L j τ Ps).filter (batchOf L D · = some g)

@[expose] public noncomputable def hRunsRound (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  ∑ p ∈ Ps, batchRuns ctx L p j (t.val + 1) (routeSet33 ctx L j (t.val + 1) p .h) (batchOf L D) π

public theorem aux_bits_of_live (j : ℕ) (t : Fin ctx.σ) {s : Fin n}
    (hs : s ∈ liveCenters33 ctx j (t.val + 1)) (x : Fin n) :
    roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1 - 1)) s x =
        (pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x).1 ∧
      roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x =
        (pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x).2 ∧
      roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1)) s x =
        ((pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x).1 ||
          (pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x).2) := by
  classical
  have h : pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x =
      (roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1 - 1)) s x,
        roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x) :=
    pair33_auxiliary_of_live ctx j t hs x
  rw [h]
  refine ⟨rfl, rfl, ?_⟩
  rw [Nat.add_sub_cancel]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, roundBallBit, decide_eq_true_eq,
    roundBallRow_cumulative_succ, Set.mem_union]

public theorem hAll_sub_live (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count)) :
    hAll ctx L j (t.val + 1) Ps ⊆ liveCenters33 ctx j (t.val + 1) :=
  route33_H_subset ctx L j (t.val + 1) Ps

@[expose] public noncomputable def runs3 (j : ℕ) (t : Fin ctx.σ) (π : Fin n ≃ Fin n) (v : Fin n) :
    ℕ :=
  globalRuns33 ctx j (.cumulative (t.val + 1 - 1)) π v + globalRuns33 ctx j (.typed (t.val + 1)) π v +
    globalRuns33 ctx j (.cumulative (t.val + 1)) π v

public theorem hRunsRound_le_global (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    hRunsRound ctx L D j t Ps π ≤
      ∑ v ∈ hAll ctx L j (t.val + 1) Ps, runs3 ctx j t (π (batchOf L D v)) v := by
  unfold hRunsRound batchRuns hAll
  rw [sum_biUnion (routeSet33_pairwiseDisjoint ctx L j (t.val + 1) Ps .h)]
  refine sum_le_sum fun p _ => sum_le_sum fun v _ => ?_
  unfold runs3
  have h1 := ch31Runs_le_globalRuns33 ctx L j p (.cumulative (t.val + 1 - 1)) (π (batchOf L D v)) v
  have h2 := ch31Runs_le_globalRuns33 ctx L j p (.typed (t.val + 1)) (π (batchOf L D v)) v
  have h3 := ch31Runs_le_globalRuns33 ctx L j p (.cumulative (t.val + 1)) (π (batchOf L D v)) v
  omega

public theorem sum_hAll_split (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ hAll ctx L j (t.val + 1) Ps, runs3 ctx j t (π (batchOf L D v)) v =
      ∑ v ∈ (hAll ctx L j (t.val + 1) Ps).filter (batchOf L D · = none), runs3 ctx j t (π none) v +
        ∑ g : Fin L.G, ∑ v ∈ denseSet ctx L D j (t.val + 1) Ps g, runs3 ctx j t (π (some g)) v := by
  rw [← sum_fiberwise (hAll ctx L j (t.val + 1) Ps) (batchOf L D)
    (fun v ↦ runs3 ctx j t (π (batchOf L D v)) v), Fintype.sum_option]
  unfold denseSet
  congr 1
  · exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  · exact sum_congr rfl fun g _ => sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]

public theorem sparse_runs_le_bitRuns3 (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Fin n ≃ Fin n) :
    ((∑ v ∈ (hAll ctx L j (t.val + 1) Ps).filter (batchOf L D · = none), runs3 ctx j t π v : ℕ) :
        ℝ) ≤
      bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
        (ordList π) := by
  set S := (hAll ctx L j (t.val + 1) Ps).filter (batchOf L D · = none)
  set P := sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D)
  have key : ∀ s ∈ S, ∀ x, pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) s x =
      P s x ∧ s ∈ liveCenters33 ctx j (t.val + 1) := by
    intro s hs x
    obtain ⟨hsA, hsb⟩ := mem_filter.1 hs
    obtain ⟨p, -, hp⟩ := mem_biUnion.1 hsA
    have hbd : s ∉ L.bd := route33_not_bd ctx L j (t.val + 1) p (c := .h) (by decide)
      ((mem_routeSet33 ctx L j (t.val + 1) p).1 hp).2.2
    have hsp : SparseCentre L D s := (batchOf_eq_none_iff hbd).1 hsb
    refine ⟨?_, hAll_sub_live ctx L j t Ps hsA⟩
    simp only [P, sparseSymbol, hsp, ↓reduceIte]
    rfl
  have h1 : ((∑ s ∈ S, globalRuns33 ctx j (.cumulative (t.val + 1 - 1)) π s : ℕ) : ℝ) ≤
      bitRunsFst P (ordList π) :=
    sum_rowRuns_le_bitRuns S _ (fun s x => (P s x).1) _ fun s hs x => by
      rw [(aux_bits_of_live ctx j t (key s hs x).2 x).1, (key s hs x).1]
  have h2 : ((∑ s ∈ S, globalRuns33 ctx j (.typed (t.val + 1)) π s : ℕ) : ℝ) ≤
      bitRunsSnd P (ordList π) :=
    sum_rowRuns_le_bitRuns S _ (fun s x => (P s x).2) _ fun s hs x => by
      rw [(aux_bits_of_live ctx j t (key s hs x).2 x).2.1, (key s hs x).1]
  have h3 : ((∑ s ∈ S, globalRuns33 ctx j (.cumulative (t.val + 1)) π s : ℕ) : ℝ) ≤
      bitRunsOr P (ordList π) :=
    sum_rowRuns_le_bitRuns S _ (fun s x => (P s x).1 || (P s x).2) _ fun s hs x => by
      rw [(aux_bits_of_live ctx j t (key s hs x).2 x).2.2, (key s hs x).1]
  rw [bitRuns3_eq_components]
  unfold runs3
  simp only [sum_add_distrib, Nat.cast_add] at h1 h2 h3 ⊢
  linarith

@[expose] public noncomputable def densePair (j : ℕ) (t : Fin ctx.σ) (I : Finset (Fin n))
    (i : Fin I.card) (x : Fin n) : Bool × Bool :=
  pairSymbol ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (denseMem L I i) x

public theorem dense_runs_le_bitRuns3 (j : ℕ) (t : Fin ctx.σ) (I : Finset (Fin n))
    (hI : I ⊆ liveCenters33 ctx j (t.val + 1)) (π : Fin n ≃ Fin n) :
    ((∑ v ∈ I, runs3 ctx j t π v : ℕ) : ℝ) ≤ bitRuns3 (densePair ctx L j t I) (ordList π) := by
  rw [sum_denseMem L I]
  set P := densePair ctx L j t I
  have hl : ∀ i : Fin I.card, denseMem L I i ∈ liveCenters33 ctx j (t.val + 1) :=
    fun i => hI (denseMem_mem L I i)
  have h1 : ((∑ i ∈ (univ : Finset (Fin I.card)),
      globalRuns33 ctx j (.cumulative (t.val + 1 - 1)) π (denseMem L I i) : ℕ) : ℝ) ≤
      bitRunsFst P (ordList π) :=
    sum_rowRuns_le_bitRuns univ _ (fun s x => (P s x).1) _ fun i _ x =>
      (aux_bits_of_live ctx j t (hl i) x).1
  have h2 : ((∑ i ∈ (univ : Finset (Fin I.card)),
      globalRuns33 ctx j (.typed (t.val + 1)) π (denseMem L I i) : ℕ) : ℝ) ≤
      bitRunsSnd P (ordList π) :=
    sum_rowRuns_le_bitRuns univ _ (fun s x => (P s x).2) _ fun i _ x =>
      (aux_bits_of_live ctx j t (hl i) x).2.1
  have h3 : ((∑ i ∈ (univ : Finset (Fin I.card)),
      globalRuns33 ctx j (.cumulative (t.val + 1)) π (denseMem L I i) : ℕ) : ℝ) ≤
      bitRunsOr P (ordList π) :=
    sum_rowRuns_le_bitRuns univ _ (fun s x => (P s x).1 || (P s x).2) _ fun i _ x =>
      (aux_bits_of_live ctx j t (hl i) x).2.2
  rw [bitRuns3_eq_components]
  unfold runs3
  simp only [sum_add_distrib, Nat.cast_add] at h1 h2 h3 ⊢
  linarith

public theorem denseSet_sub_live (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (g : Fin L.G) : denseSet ctx L D j (t.val + 1) Ps g ⊆ liveCenters33 ctx j (t.val + 1) :=
  (filter_subset _ _).trans (hAll_sub_live ctx L j t Ps)

public theorem hRunsRound_le_bitRuns3 (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    (hRunsRound ctx L D j t Ps π : ℝ) ≤
      bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) (ordList (π none)) +
        ∑ g : Fin L.G, bitRuns3 (densePair ctx L j t (denseSet ctx L D j (t.val + 1) Ps g))
          (ordList (π (some g))) := by
  have hA := hRunsRound_le_global ctx L D j t Ps π
  rw [sum_hAll_split] at hA
  have hA' : (hRunsRound ctx L D j t Ps π : ℝ) ≤
      ((∑ v ∈ (hAll ctx L j (t.val + 1) Ps).filter (batchOf L D · = none),
          runs3 ctx j t (π none) v : ℕ) : ℝ) +
        ∑ g : Fin L.G, ((∑ v ∈ denseSet ctx L D j (t.val + 1) Ps g,
          runs3 ctx j t (π (some g)) v : ℕ) : ℝ) := by
    exact_mod_cast hA
  refine hA'.trans (add_le_add (sparse_runs_le_bitRuns3 ctx L D j t Ps (π none))
    (sum_le_sum fun g _ => dense_runs_le_bitRuns3 ctx L j t _ (denseSet_sub_live ctx L D j t Ps g)
      (π (some g))))

public theorem sum_hRoute36Calls_eq (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n)
    (oPrev oS oC : Fin n ≃ Fin n) :
    ∑ p ∈ Ps, hRoute36Calls (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) (t.val + 1)
        (routeSet33 ctx L j (t.val + 1) p .h) (batchOf L D) π oPrev oS oC =
      ∑ p ∈ Ps, ((1 + 3 * ((routeSet33 ctx L j (t.val + 1) p .h).image (batchOf L D)).card) *
          (pieceGround74 ctx L p).card +
        (routeSet33 ctx L j (t.val + 1) p .h).card *
          (2 * repQ31 ctx raw j (.cumulative (t.val + 1 - 1)) + repQ31 ctx raw j (.typed (t.val + 1)) +
            repQ31 ctx raw j (.cumulative (t.val + 1))) +
        (3 * ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
            ch31Runs ctx L j p (.cumulative (t.val + 1 - 1)) oPrev v +
          ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h, ch31Runs ctx L j p (.typed (t.val + 1)) oS v +
          ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
            ch31Runs ctx L j p (.cumulative (t.val + 1)) oC v) +
        ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
          (2 * excCount33 ctx L raw j p (.cumulative (t.val + 1 - 1)) v +
            excCount33 ctx L raw j p (.typed (t.val + 1)) v +
            excCount33 ctx L raw j p (.cumulative (t.val + 1)) v)) +
        hRunsRound ctx L D j t Ps π := by
  unfold hRunsRound
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => hRoute36Calls_legPieceCost ctx L raw j p _ _ _ _ _ _ _

public theorem denseSet_eq_hBatch (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hval : L.Valid point Δ) (j τ : ℕ)
    {Ps : Finset (Fin L.count)} {p : Fin L.count} (hp : p ∈ Ps) {g : Fin L.G} {v : Fin n}
    (hv : v ∈ hBatch ctx L D j τ p (some g)) :
    denseSet ctx L D j τ Ps g = hBatch ctx L D j τ p (some g) := by
  ext w
  unfold denseSet hAll
  rw [mem_filter, mem_biUnion, mem_hBatch]
  constructor
  · rintro ⟨⟨p', -, hw⟩, hb⟩
    refine ⟨?_, hb⟩
    have hv' := (mem_hBatch ctx L D j τ p).1 hv
    have hgw := (batchOf_eq_some_iff.1 hb).2
    have hgv := (batchOf_eq_some_iff.1 hv'.2).2
    have hpw := ((mem_routeSet33 ctx L j τ p').1 hw).1
    have hpv := ((mem_routeSet33 ctx L j τ p).1 hv'.1).1
    rw [StaticData74.mem_piece] at hpw hpv
    have := ((hval.grp_spec w v).1 (hgw.trans hgv.symm)).1
    have hpp : p' = p := hpw.symm.trans (this.trans hpv)
    exact hpp ▸ hw
  · rintro ⟨hw, hb⟩
    exact ⟨⟨p, hp, hw⟩, hb⟩

end Bridge

section Expect

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def denseBatches (Js : Finset ℕ) (t : Fin ctx.σ)
    (Ps : ℕ → Finset (Fin L.count)) : Finset (ℕ × Fin L.G) :=
  (Js ×ˢ univ).filter fun b ↦ (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2).Nonempty

public theorem bitRuns3_densePair_empty (j : ℕ) (t : Fin ctx.σ) {I : Finset (Fin n)}
    (hI : I = ∅) (l : List (Fin n)) : bitRuns3 (densePair ctx L j t I) l = 0 := by
  subst hI
  exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by simp)

public theorem sum_dense_eq (Js : Finset ℕ) (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (X : ℕ → Fin L.G → ℝ)
    (hX : ∀ j g, denseSet ctx L D j (t.val + 1) (Ps j) g = ∅ → X j g = 0) :
    ∑ j ∈ Js, ∑ g, X j g = ∑ b ∈ denseBatches ctx L D Js t Ps, X b.1 b.2 := by
  unfold denseBatches
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun j _ => sum_congr rfl fun g _ => ?_
  split_ifs with h
  · rfl
  · rw [hX j g (not_nonempty_iff_eq_empty.1 h)]

public theorem sum_card_denseSet_le (j τ : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ g : Fin L.G, (denseSet ctx L D j τ Ps g).card ≤ n := by
  have e := sum_fiberwise (hAll ctx L j τ Ps) (batchOf L D) (fun _ ↦ (1 : ℕ))
  rw [Fintype.sum_option, ← card_eq_sum_ones] at e
  simp only [← card_eq_sum_ones] at e
  unfold denseSet
  calc _ ≤ ((hAll ctx L j τ Ps).filter (batchOf L D · = none)).card +
        ∑ g : Fin L.G, ((hAll ctx L j τ Ps).filter (batchOf L D · = some g)).card := le_add_self
    _ = _ := e
    _ ≤ n := (card_le_univ _).trans (by simp)

public theorem denseSet_groupHyp (hval : L.Valid ctx.point ctx.Δ) (anchor : Fin L.G → Fin n)
    (hanchor : ∀ g, L.grpOf (anchor g) = g) (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (g : Fin L.G) :
    GroupHyp (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (anchor g)
      (denseMem L (denseSet ctx L D j (t.val + 1) Ps g)) := by
  intro i
  have hv := denseMem_mem L _ i
  set v := denseMem L (denseSet ctx L D j (t.val + 1) Ps g) i
  obtain ⟨hA, hb⟩ := mem_filter.1 hv
  have hlive := (mem_liveCenters33_iff ctx j (t.val + 1) v).1 (hAll_sub_live ctx L j t Ps hA)
  have hg : L.grpOf v = g := (batchOf_eq_some_iff.1 hb).2
  have hcell := ((hval.grp_spec (anchor g) v).1 ((hanchor g).trans hg.symm)).2
  exact ⟨edist_le_one_of_halfUnitCell_eq ctx.point hcell, hlive.1, hlive.2⟩

public theorem hRuns_uavg_le (hn : 0 < n) (hD : 0 < D) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ D ^ 2)
    (hval : L.Valid ctx.point ctx.Δ) (t : Fin ctx.σ) (Js : Finset ℕ)
    (Ps : ℕ → Finset (Fin L.count))
    (π : ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n, (ordList (π j none u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y)
    (hde : ∀ j ∈ Js, ∀ g : Fin L.G, ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty)
      (u : Fin (D ^ 2) → Fin n),
      ((ordList (π j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) k)).Pairwise (· ≤ ·)) :
    ((n : ℝ) + 2) ^ 8 * uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ)) ≤
      Js.card * (3 * (((n : ℝ) + 2) ^ 8 * ((n : ℝ) * (anchorConst 81 * (((D ^ 2 : ℕ) : ℝ) + 1) ^ 4) +
          (n : ℝ) * tau n (D ^ 2)) + (n : ℝ) ^ 3) + 3 * (((n : ℝ) + 2) ^ 8 * n)) +
        3 * (((n : ℝ) + 2) ^ 8 * ((Js.card * (25 * ((k : ℝ) + 1) ^ 8) +
          128 * n * Real.log ((n : ℝ) + 2) / k) * n) + Js.card * (n : ℝ) ^ 2 * n) +
        3 * (((n : ℝ) + 2) ^ 8 * (Js.card * n)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose anchor hanchor using hval.grp_surj
  set P : ℝ := ((n : ℝ) + 2) ^ 8 with hP
  have hP0 : 0 ≤ P := by positivity
  set dbat := denseBatches ctx L D Js t Ps with hdbat
  have hmem : ∀ b ∈ dbat, (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2).Nonempty :=
    fun b hb => (mem_filter.1 hb).2
  have hJ : ∀ b ∈ dbat, b.1 ∈ Js := fun b hb => (mem_product.1 (mem_filter.1 hb).1).1

  set Spar : ℕ → (Fin (D ^ 2) → Fin n) → ℝ := fun j u =>
    bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
      (ordList (π j none u)) with hSpar
  set mb : ℕ × Fin L.G → ℕ := fun b => (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2).card
    with hmb
  set Var : ℕ × Fin L.G → (Fin (D ^ 2) → Fin n) → ℝ := fun b u =>
    variation (memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
      (ctx.radius b.1) (denseMem L (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2)))
      (ordList (π b.1 (some b.2) u)) with hVar

  have hpt : ∀ u : Fin (D ^ 2) → Fin n,
      ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ) ≤
        ∑ j ∈ Js, Spar j u + ∑ b ∈ dbat.attach, (3 * Var b.1 u + 3 * (mb b.1 : ℝ)) := by
    intro u
    have h1 : ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ) ≤
        ∑ j ∈ Js, (Spar j u + ∑ g : Fin L.G, bitRuns3
          (densePair ctx L j t (denseSet ctx L D j (t.val + 1) (Ps j) g))
          (ordList (π j (some g) u))) :=
      sum_le_sum fun j _ => hRunsRound_le_bitRuns3 ctx L D j t (Ps j) (fun b => π j b u)
    rw [sum_add_distrib, sum_dense_eq ctx L D Js t Ps _
      (fun j g h => bitRuns3_densePair_empty ctx L j t h _),
      ← sum_attach dbat] at h1
    refine h1.trans (add_le_add le_rfl (sum_le_sum fun b _ => ?_))
    have := bitRuns3_le (densePair ctx L b.1.1 t (denseSet ctx L D b.1.1 (t.val + 1) (Ps b.1.1) b.1.2))
      (ordList (π b.1.1 (some b.1.2) u))
    rw [Fintype.card_fin] at this
    exact this
  have havg := uavg_mono hpt
  have e : uavg (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j ∈ Js, Spar j u + ∑ b ∈ dbat.attach, (3 * Var b.1 u + 3 * (mb b.1 : ℝ))) =
      ∑ j ∈ Js, uavg (Spar j) + (3 * ∑ b ∈ dbat.attach, uavg (Var b.1) +
        3 * ∑ b ∈ dbat.attach, (mb b.1 : ℝ)) := by
    rw [uavg_add, uavg_sum, uavg_sum]
    simp only [uavg_add, uavg_mul_left, uavg_const]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [e] at havg

  have hS : P * ∑ j ∈ Js, uavg (Spar j) ≤
      Js.card * (3 * (P * ((n : ℝ) * (anchorConst 81 * (((D ^ 2 : ℕ) : ℝ) + 1) ^ 4) +
          (n : ℝ) * tau n (D ^ 2)) + (n : ℝ) ^ 3) + 3 * (P * n)) := by
    rw [mul_sum]
    have : ∀ j ∈ Js, P * uavg (Spar j) ≤
        3 * (P * ((n : ℝ) * (anchorConst 81 * (((D ^ 2 : ℕ) : ℝ) + 1) ^ 4) +
          (n : ℝ) * tau n (D ^ 2)) + (n : ℝ) ^ 3) + 3 * (P * n) := by
      intro j hj
      have h := d3_uavg_sparse_runs_le ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (SparseCentre L D) (K := D ^ 2) (k := D ^ 2) (by positivity) le_rfl
        (occ_sparseCentre' hval D) (fun u => ordList (π j none u)) (fun u => ordList_nodup _)
        (hsp j hj)
      simp only [Fintype.card_fin] at h
      exact h
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]

  let B : (b : {b // b ∈ dbat}) → DenseBatch (thresholdGraph ctx.point 1) (auxM₁ ctx t)
      (auxM₂ ctx t) (anchor b.1.2) (ctx.radius b.1.1) n (D ^ 2) k univ := fun b =>
    { m := mb b.1
      pos := card_pos.2 (hmem b.1 b.2)
      le := (card_le_univ _).trans (by simp)
      mem := denseMem L (denseSet ctx L D b.1.1 (t.val + 1) (Ps b.1.1) b.1.2)
      hyp := denseSet_groupHyp ctx L D hval anchor hanchor b.1.1 t (Ps b.1.1) b.1.2
      ord := fun u => ordList (π b.1.1 (some b.1.2) u)
      nodup := fun u => ordList_nodup _
      sub := fun _ _ _ => mem_univ _
      sorted := hde b.1.1 (hJ b.1 b.2) b.1.2 (hmem b.1 b.2) }
  have hD5 := dense_total_uavg_le_threshold ctx.point (auxM₁ ctx t) (auxM₂ ctx t) hk0 hk
    (univ : Finset (Fin n)) n (denseGroups L D) anchor (fun g => L.groupSize g) Js.card
    dbat.attach (fun b => b.1.2) (fun b => ctx.radius b.1.1) B
    (fun b _ => by
      obtain ⟨v, hv⟩ := hmem b.1 b.2
      simp only [denseGroups, mem_filter, mem_univ, true_and]
      exact (batchOf_eq_some_iff.1 (mem_filter.1 hv).2).1)
    (fun b _ b' _ hg hr => by
      have hr' : ((b.1.1 : ℕ) : ℤ) = b'.1.1 := by
        simp only [Section74Context.radius] at hr
        linarith
      exact Subtype.ext (Prod.ext (by exact_mod_cast hr') hg))
    (fun b _ => card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and]
      exact (batchOf_eq_some_iff.1 (mem_filter.1 hv).2).2)
    (fun g _ => card_le_card_of_injOn (fun b => b.1.1)
      (fun b _ => hJ b.1 b.2)
      (fun b hb b' hb' h => by
        have hg := (mem_filter.1 hb).2
        have hg' := (mem_filter.1 hb').2
        exact Subtype.ext (Prod.ext h (hg.trans hg'.symm))))
  simp only [card_univ, Fintype.card_fin] at hD5
  have hW : ∑ g ∈ denseGroups L D, ((L.groupSize g : ℕ) : ℝ) ≤ n := by
    exact_mod_cast sum_groupSize_le L (denseGroups L D)
  have hW0 : 0 ≤ ∑ g ∈ denseGroups L D, ((L.groupSize g : ℕ) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcoef : 0 ≤ (Js.card : ℝ) * (25 * ((k : ℝ) + 1) ^ 8) +
      128 * n * Real.log ((n : ℝ) + 2) / k := by
    have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    positivity
  have hDv : P * ∑ b ∈ dbat.attach, uavg (Var b.1) ≤
      P * ((Js.card * (25 * ((k : ℝ) + 1) ^ 8) + 128 * n * Real.log ((n : ℝ) + 2) / k) * n) +
        Js.card * (n : ℝ) ^ 2 * n := by
    refine le_trans hD5 ?_
    · have a1 := mul_le_mul_of_nonneg_left hW hcoef
      have a2 := mul_le_mul_of_nonneg_left a1 hP0
      have a3 := mul_le_mul_of_nonneg_left hW
        (by positivity : (0 : ℝ) ≤ (Js.card : ℝ) * (n : ℝ) ^ 2)
      linarith

  have hM : ∑ b ∈ dbat.attach, (mb b.1 : ℝ) ≤ Js.card * n := by
    rw [sum_attach dbat (fun b => (mb b : ℝ)),
      ← sum_dense_eq ctx L D Js t Ps (fun j g => ((denseSet ctx L D j (t.val + 1) (Ps j) g).card : ℝ))
        (fun j g h => by simp [h])]
    have : ∀ j ∈ Js, ∑ g : Fin L.G, ((denseSet ctx L D j (t.val + 1) (Ps j) g).card : ℝ) ≤ n :=
      fun j _ => by exact_mod_cast sum_card_denseSet_le ctx L D j (t.val + 1) (Ps j)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have hM' := mul_le_mul_of_nonneg_left hM hP0
  have havg' := mul_le_mul_of_nonneg_left havg hP0
  have e2 : P * (∑ j ∈ Js, uavg (Spar j) + (3 * ∑ b ∈ dbat.attach, uavg (Var b.1) +
      3 * ∑ b ∈ dbat.attach, (mb b.1 : ℝ))) =
      P * ∑ j ∈ Js, uavg (Spar j) + 3 * (P * ∑ b ∈ dbat.attach, uavg (Var b.1)) +
        3 * (P * ∑ b ∈ dbat.attach, (mb b.1 : ℝ)) := by ring
  rw [e2] at havg'
  linarith [havg', hS, hDv, hM']

public theorem hRuns_uavg_le_D (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    (t : Fin ctx.σ) (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n, (ordList (π j none u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y)
    (hde : ∀ j ∈ Js, ∀ g : Fin L.G, ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty)
      (u : Fin (D ^ 2) → Fin n),
      ((ordList (π j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    ((n : ℝ) + 2) ^ 8 * uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ)) ≤
      ((n : ℝ) + 2) ^ 8 * ((288 * (anchorConst 81 : ℝ) + 115236) * n * (D : ℝ) ^ 9 +
        528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) + 36 * D * (n : ℝ) ^ 3 := by
  have h := hRuns_uavg_le ctx L D hn hD hD (Nat.le_self_pow two_ne_zero D) hval t Js Ps π hsp hde
  set P : ℝ := ((n : ℝ) + 2) ^ 8
  set N : ℝ := ((n : ℕ) : ℝ) with hNdef
  set d : ℝ := ((D : ℕ) : ℝ) with hddef
  set ρ : ℝ := ((Js.card : ℕ) : ℝ) with hρdef
  set lam : ℝ := Real.log ((n : ℝ) + 2)
  set C : ℝ := (anchorConst 81 : ℝ)
  have hP : 0 ≤ P := by positivity
  have hN : 0 ≤ N := Nat.cast_nonneg n
  have hd1 : 1 ≤ d := by simp only [d]; exact_mod_cast hD
  have hd0 : 0 < d := by linarith
  have hρ : ρ ≤ 6 * d := by
    have : (Js.card : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hJs
    simp only [ρ, d]
    linarith
  have hρ0 : 0 ≤ ρ := Nat.cast_nonneg _
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hcast : (((D ^ 2 : ℕ) : ℕ) : ℝ) = d ^ 2 := by simp only [d]; push_cast; ring
  have htau : tau n (D ^ 2) = 8 * N * lam / d ^ 2 := by
    unfold tau
    rw [hcast]
  rw [hcast, htau] at h
  have hd8 : 0 ≤ d ^ 8 := by positivity
  have hd9 : d ≤ d ^ 9 := by
    calc d = d * 1 := by ring
      _ ≤ d * d ^ 8 := mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) hd0.le
      _ = d ^ 9 := by ring
  have hq1 : (d ^ 2 + 1) ^ 4 ≤ 16 * d ^ 8 := by
    have h1 : d ^ 2 + 1 ≤ 2 * d ^ 2 := by nlinarith
    calc (d ^ 2 + 1) ^ 4 ≤ (2 * d ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * d ^ 8 := by ring
  have hq2 : (d + 1) ^ 8 ≤ 256 * d ^ 8 := by
    calc (d + 1) ^ 8 ≤ (2 * d) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = 256 * d ^ 8 := by ring

  have hdne : d ≠ 0 := hd0.ne'
  have hm1 : ρ * (d ^ 2 + 1) ^ 4 ≤ 6 * d * (16 * d ^ 8) :=
    mul_le_mul hρ hq1 (by positivity) (by positivity)
  have t1 : ρ * (C * (d ^ 2 + 1) ^ 4) ≤ 96 * C * d ^ 9 := by
    calc ρ * (C * (d ^ 2 + 1) ^ 4) = C * (ρ * (d ^ 2 + 1) ^ 4) := by ring
      _ ≤ C * (6 * d * (16 * d ^ 8)) := mul_le_mul_of_nonneg_left hm1 hC
      _ = 96 * C * d ^ 9 := by ring
  have t2 : ρ * (8 * N * lam / d ^ 2) ≤ 48 * N * lam / d := by
    have hx : 0 ≤ 8 * N * lam / d := by positivity
    have hr : ρ / d ≤ 6 := by rw [div_le_iff₀ hd0]; linarith
    calc ρ * (8 * N * lam / d ^ 2) = (ρ / d) * (8 * N * lam / d) := by field_simp
      _ ≤ 6 * (8 * N * lam / d) := mul_le_mul_of_nonneg_right hr hx
      _ = 48 * N * lam / d := by ring
  have hm3 : ρ * (d + 1) ^ 8 ≤ 6 * d * (256 * d ^ 8) :=
    mul_le_mul hρ hq2 (by positivity) (by positivity)
  have t3 : ρ * (25 * (d + 1) ^ 8) ≤ 38400 * d ^ 9 := by
    calc ρ * (25 * (d + 1) ^ 8) = 25 * (ρ * (d + 1) ^ 8) := by ring
      _ ≤ 25 * (6 * d * (256 * d ^ 8)) := by linarith
      _ = 38400 * d ^ 9 := by ring
  have t4 : ρ ≤ 6 * d ^ 9 := by linarith
  have e1 : (Js.card : ℝ) * (3 * (P * (N * (C * (d ^ 2 + 1) ^ 4) + N * (8 * N * lam / d ^ 2)) +
      N ^ 3) + 3 * (P * N)) =
      3 * (P * N) * (ρ * (C * (d ^ 2 + 1) ^ 4)) + 3 * (P * N) * (ρ * (8 * N * lam / d ^ 2)) +
        3 * N ^ 3 * ρ + 3 * (P * N) * ρ := by ring
  have e2 : 3 * (P * (((Js.card : ℝ) * (25 * ((D : ℝ) + 1) ^ 8) + 128 * N * lam / D) * N) +
      (Js.card : ℝ) * N ^ 2 * N) + 3 * (P * ((Js.card : ℝ) * N)) =
      3 * (P * N) * (ρ * (25 * (d + 1) ^ 8)) + 384 * (P * N) * (N * lam / d) +
        3 * N ^ 3 * ρ + 3 * (P * N) * ρ := by
    simp only [ρ, d]
    ring
  have hPN : 0 ≤ P * N := mul_nonneg hP hN
  have hN3 : 0 ≤ N ^ 3 := by positivity
  have u1 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 3 * (P * N))
  have u2 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 3 * (P * N))
  have u3 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 3 * (P * N))
  have u4 := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ 3 * (P * N))
  have u5 := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 3 * N ^ 3)
  rw [add_assoc, e2, e1] at h
  have e3 : P * ((288 * C + 115236) * N * d ^ 9 + 528 * N ^ 2 * lam / d) + 36 * d * N ^ 3 =
      288 * (P * N) * (C * d ^ 9) + 115236 * (P * N) * d ^ 9 + 528 * (P * N) * (N * lam / d) +
        36 * d * N ^ 3 := by ring
  rw [e3]
  have e4 : 3 * (P * N) * (48 * N * lam / d) = 144 * (P * N) * (N * lam / d) := by ring
  have e5 : 3 * (P * N) * (96 * C * d ^ 9) = 288 * (P * N) * (C * d ^ 9) := by ring
  rw [e4] at u2
  rw [e5] at u1
  linarith [u1, u2, u3, u4, u5]

public theorem hRuns_uavg_le_types (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ Js, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    ((n : ℝ) + 2) ^ 8 * uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ t : Fin ctx.σ, ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) ≤
      ctx.σ * (((n : ℝ) + 2) ^ 8 * ((288 * (anchorConst 81 : ℝ) + 115236) * n * (D : ℝ) ^ 9 +
        528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) + 36 * D * (n : ℝ) ^ 3) := by
  rw [uavg_sum, mul_sum]
  calc _ ≤ ∑ _t : Fin ctx.σ, (((n : ℝ) + 2) ^ 8 * ((288 * (anchorConst 81 : ℝ) + 115236) * n *
          (D : ℝ) ^ 9 + 528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) + 36 * D * (n : ℝ) ^ 3) :=
        sum_le_sum fun t _ => hRuns_uavg_le_D ctx L D hn hD hval t Js hJs Ps (π t) (hsp t) (hde t)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Expect

end BeyondImp036Partition

#print axioms BeyondImp036Partition.sum_groupSize_le
#print axioms BeyondImp036Partition.card_denseGroups_lt
#print axioms BeyondImp036Partition.occ_sparseCentre
#print axioms BeyondImp036Partition.occ_sparseCentre'
#print axioms BeyondImp036Partition.batchOf_eq_some_iff
#print axioms BeyondImp036Partition.batchOf_eq_none_iff
#print axioms BeyondImp036Partition.mem_hBatch
#print axioms BeyondImp036Partition.not_bd_of_mem_hBatch
#print axioms BeyondImp036Partition.sparse_of_mem_hBatch_none
#print axioms BeyondImp036Partition.mem_hBatch_some
#print axioms BeyondImp036Partition.hBatch_partition
#print axioms BeyondImp036Partition.sum_card_denseBatches_le
#print axioms BeyondImp036Partition.sum_batches_eq
#print axioms BeyondImp036Partition.legPieceCost33_eq_sum
#print axioms BeyondImp036Partition.type33Calls_eq_hRoute33
#print axioms BeyondImp036Partition.hRoute36Calls_single
#print axioms BeyondImp036Partition.hRoute36Calls_legPieceCost
#print axioms BeyondImp036Partition.hRoute36Calls_conv33Charge
#print axioms BeyondImp036Partition.hRoute33Calls_legPieceCost
#print axioms BeyondImp036Partition.ordList_nodup
#print axioms BeyondImp036Partition.denseMem_injective
#print axioms BeyondImp036Partition.denseMem_mem
#print axioms BeyondImp036Partition.image_denseMem
#print axioms BeyondImp036Partition.sum_denseMem
#print axioms BeyondImp036Partition.aux_bits_of_live
#print axioms BeyondImp036Partition.hAll_sub_live
#print axioms BeyondImp036Partition.hRunsRound_le_global
#print axioms BeyondImp036Partition.sum_hAll_split
#print axioms BeyondImp036Partition.sparse_runs_le_bitRuns3
#print axioms BeyondImp036Partition.dense_runs_le_bitRuns3
#print axioms BeyondImp036Partition.denseSet_sub_live
#print axioms BeyondImp036Partition.hRunsRound_le_bitRuns3
#print axioms BeyondImp036Partition.sum_hRoute36Calls_eq
#print axioms BeyondImp036Partition.denseSet_eq_hBatch
#print axioms BeyondImp036Partition.bitRuns3_densePair_empty
#print axioms BeyondImp036Partition.sum_dense_eq
#print axioms BeyondImp036Partition.sum_card_denseSet_le
#print axioms BeyondImp036Partition.denseSet_groupHyp
#print axioms BeyondImp036Partition.hRuns_uavg_le
#print axioms BeyondImp036Partition.hRuns_uavg_le_D
#print axioms BeyondImp036Partition.hRuns_uavg_le_types
