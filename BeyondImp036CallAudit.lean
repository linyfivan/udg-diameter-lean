module

public import BeyondImp036RunsAudit
public import BeyondImp035LedgerAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Call

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Prev BeyondImp033Layout BeyondImp033Q5 BeyondImp033Conv
  BeyondImp033Charge BeyondImp033Ledger BeyondImp035Partition BeyondImp035Spec BeyondImp035Charge
  BeyondImp035Ledger BeyondImp036Partition BeyondImp036Runs

section Calls

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def type36Calls (u : Draws33 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (t : Fin ctx.σ) (π : Option (Fin L.G) → Fin n ≃ Fin n)
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) : ℕ :=
  c .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j)
      (ordS33 ctx u j t) +
    if 0 < (t : ℕ) then
      c (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
          (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) +
        c (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y)
          (ordS33 ctx u j t) (ordC33 ctx u j t) +
        hRoute36Calls c ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L D) π
          (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) (ordC33 ctx u j t)
    else
      c (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) (ordS33 ctx u j t) (ordC33 ctx u j t)

@[expose] public noncomputable def piece36Calls (u : Draws33 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n)
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) : ℕ :=
  ∑ t : Fin ctx.σ, type36Calls ctx L D u j p t (π t) c +
    c .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx))

@[expose] public noncomputable def piece36Runs (u : Draws33 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  piece36Calls ctx L D u j p π (runCharge36 ctx L j p)

@[expose] public noncomputable def piece36LegCost
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ℕ :=
  piece36Calls ctx L D u j p π fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta

@[expose] public noncomputable def piece36Conv (cg : ℕ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ℕ :=
  piece36Calls ctx L D u j p π fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta

@[expose] public noncomputable def hBatchCount (j : ℕ) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  ((routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L D)).card

@[expose] public noncomputable def denseBatchCount (j τ : ℕ) (p : Fin L.count) : ℕ :=
  ((denseGroups L D).filter fun g ↦ (hBatch ctx L D j τ p (some g)).Nonempty).card

@[expose] public noncomputable def piece36CallCount (j : ℕ) (p : Fin L.count) : ℕ :=
  ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then 4 + 3 * hBatchCount ctx L D j t p else 2) + 1

end Calls

@[expose] public def piece36BaseCount (σ : ℕ) : ℕ :=
  ∑ t : Fin σ, (if 0 < (t : ℕ) then 7 else 2) + 1

section Linear

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem hRoute36Calls_lin {β : Type*} [DecidableEq β] (a b : ℕ)
    (c₁ c₂ : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) (τ : ℕ)
    (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oP oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (fun f I so ta ↦ a * c₁ f I so ta + b * c₂ f I so ta) τ H bat π oP oS oC =
      a * hRoute36Calls c₁ τ H bat π oP oS oC + b * hRoute36Calls c₂ τ H bat π oP oS oC := by
  unfold hRoute36Calls
  simp only [mul_add, mul_sum, sum_add_distrib]
  ring

public theorem type36Calls_lin (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (t : Fin ctx.σ) (π : Option (Fin L.G) → Fin n ≃ Fin n) (a b : ℕ)
    (c₁ c₂ : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) :
    type36Calls ctx L D u j p t π (fun f I so ta ↦ a * c₁ f I so ta + b * c₂ f I so ta) =
      a * type36Calls ctx L D u j p t π c₁ + b * type36Calls ctx L D u j p t π c₂ := by
  unfold type36Calls
  rw [hRoute36Calls_lin]
  split_ifs <;> ring

public theorem piece36Calls_lin (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) (a b : ℕ)
    (c₁ c₂ : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) :
    piece36Calls ctx L D u j p π (fun f I so ta ↦ a * c₁ f I so ta + b * c₂ f I so ta) =
      a * piece36Calls ctx L D u j p π c₁ + b * piece36Calls ctx L D u j p π c₂ := by
  unfold piece36Calls
  simp only [type36Calls_lin, sum_add_distrib, ← mul_sum]
  ring

public theorem hRoute36Calls_one {β : Type*} [DecidableEq β] (τ : ℕ) (H : Finset (Fin n))
    (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oP oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (fun _ _ _ _ ↦ 1) τ H bat π oP oS oC = 1 + 3 * (H.image bat).card := by
  unfold hRoute36Calls
  simp only [sum_const, smul_eq_mul]
  ring

public theorem type36Calls_one (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (t : Fin ctx.σ) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    type36Calls ctx L D u j p t π (fun _ _ _ _ ↦ 1) =
      if 0 < (t : ℕ) then 4 + 3 * hBatchCount ctx L D j t p else 2 := by
  unfold type36Calls hBatchCount
  rw [hRoute36Calls_one]
  split_ifs <;> ring

public theorem piece36Calls_one (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36Calls ctx L D u j p π (fun _ _ _ _ ↦ 1) = piece36CallCount ctx L D j p := by
  unfold piece36Calls piece36CallCount
  simp only [type36Calls_one]

public theorem piece36LegCost_eq (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36LegCost ctx L D raw u j p π =
      piece36CallCount ctx L D j p * (pieceGround74 ctx L p).card +
        piece36Calls ctx L D u j p π (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
        piece36Runs ctx L D u j p π +
        piece36Calls ctx L D u j p π (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j p f v) := by
  unfold piece36LegCost piece36Runs
  set R := (pieceGround74 ctx L p).card
  set q : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ :=
    fun f I _ _ ↦ I.card * repQ31 ctx raw j f
  set e : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ :=
    fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j p f v
  set r := runCharge36 ctx L j p
  have h1 := piece36Calls_lin ctx L D u j p π R 1 (fun _ _ _ _ ↦ 1)
    (fun f I so ta ↦ q f I so ta + r f I so ta + e f I so ta)
  have h2 := piece36Calls_lin ctx L D u j p π 1 1 (fun f I so ta ↦ q f I so ta + r f I so ta) e
  have h3 := piece36Calls_lin ctx L D u j p π 1 1 q r
  simp only [one_mul, mul_one] at h1 h2 h3
  have e0 : (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) =
      fun f I so ta ↦ R + (q f I so ta + r f I so ta + e f I so ta) := by
    funext f I so ta
    simp only [legPieceCost33, q, r, e, runCharge36, R]
    ring
  rw [e0, h1, h2, h3, piece36Calls_one]
  ring

public theorem piece36Conv_eq (cg : ℕ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36Conv ctx L D cg raw u j p π =
      cg * (lg31 n + 1) *
        (piece36LegCost ctx L D raw u j p π + piece36CallCount ctx L D j p * (n + 1)) := by
  have h := piece36Calls_lin ctx L D u j p π (cg * (lg31 n + 1)) (cg * (lg31 n + 1) * (n + 1))
    (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) (fun _ _ _ _ ↦ 1)
  have e0 : (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) =
      fun f I so ta ↦ cg * (lg31 n + 1) * legPieceCost33 ctx L raw j p f I so ta +
        cg * (lg31 n + 1) * (n + 1) * 1 := by
    funext f I so ta
    unfold conv33Charge
    ring
  unfold piece36Conv
  rw [e0, h, piece36Calls_one]
  unfold piece36LegCost
  ring

end Linear

section Count

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem hBatchCount_le (j : ℕ) (t : Fin ctx.σ) (p : Fin L.count) :
    hBatchCount ctx L D j t p ≤ 1 + denseBatchCount ctx L D j ((t : ℕ) + 1) p := by
  classical
  unfold hBatchCount denseBatchCount
  have hsub : (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L D) ⊆
      insert none (((denseGroups L D).filter
        fun g ↦ (hBatch ctx L D j ((t : ℕ) + 1) p (some g)).Nonempty).image some) := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    rcases hbv : batchOf L D v with _ | g
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.2 ⟨g, mem_filter.2 ⟨?_, ⟨v,
        (mem_hBatch ctx L D j _ p).2 ⟨hv, hbv⟩⟩⟩, rfl⟩)
      simp only [denseGroups, mem_filter, mem_univ, true_and]
      exact (batchOf_eq_some_iff.1 hbv).1
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_insert_le _ _
    _ = _ := by rw [card_image_of_injective _ (Option.some_injective _)]; ring

public theorem card_pieceGround_le (p : Fin L.count) : (pieceGround74 ctx L p).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

public theorem sum_hRoute36_overhead_le {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count)) :
    ∑ P ∈ Ps, (1 + 3 * hBatchCount ctx L D j t P) * ((pieceGround74 ctx L P).card + n + 1) ≤
      (2 * n + 1) * (4 * Ps.card + 3 * (denseGroups L D).card) := by
  have hd := sum_card_denseBatches_le ctx L D j ((t : ℕ) + 1) hval Ps
  calc _ ≤ ∑ P ∈ Ps, (2 * n + 1) * (4 + 3 * denseBatchCount ctx L D j ((t : ℕ) + 1) P) :=
        sum_le_sum fun P _ ↦ by
          have h1 := hBatchCount_le ctx L D j t P
          have h2 := card_pieceGround_le ctx L P
          rw [mul_comm (2 * n + 1)]
          exact Nat.mul_le_mul (by omega) (by omega)
    _ = (2 * n + 1) * (4 * Ps.card + 3 * ∑ P ∈ Ps, denseBatchCount ctx L D j ((t : ℕ) + 1) P) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
        ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold denseBatchCount; omega)

public theorem sum_type36Count_le {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count)) :
    ∑ P ∈ Ps, (4 + 3 * hBatchCount ctx L D j t P) ≤ 7 * Ps.card + 3 * (denseGroups L D).card := by
  have hd := sum_card_denseBatches_le ctx L D j ((t : ℕ) + 1) hval Ps
  calc _ ≤ ∑ P ∈ Ps, (7 + 3 * denseBatchCount ctx L D j ((t : ℕ) + 1) P) :=
        sum_le_sum fun P _ ↦ by have := hBatchCount_le ctx L D j t P; omega
    _ = 7 * Ps.card + 3 * ∑ P ∈ Ps, denseBatchCount ctx L D j ((t : ℕ) + 1) P := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
        ring
    _ ≤ _ := by unfold denseBatchCount; omega

public theorem piece36BaseCount_eq {σ : ℕ} (h : 0 < σ) : piece36BaseCount σ = 7 * σ - 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, σ = k + 1 := ⟨σ - 1, by omega⟩
  unfold piece36BaseCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_irrefl, ↓reduceIte, Fin.val_succ, Nat.succ_pos, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  omega

public theorem piece36CallCount_le (j : ℕ) (p : Fin L.count) :
    piece36CallCount ctx L D j p ≤
      piece36BaseCount ctx.σ + 3 * ∑ t : Fin ctx.σ, denseBatchCount ctx L D j ((t : ℕ) + 1) p := by
  unfold piece36CallCount piece36BaseCount
  have h : ∀ t : Fin ctx.σ,
      (if 0 < (t : ℕ) then 4 + 3 * hBatchCount ctx L D j t p else 2) ≤
        (if 0 < (t : ℕ) then 7 else 2) + 3 * denseBatchCount ctx L D j ((t : ℕ) + 1) p := by
    intro t
    have := hBatchCount_le ctx L D j t p
    split_ifs <;> omega
  have := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin ctx.σ))) ↦ h t
  rw [sum_add_distrib, ← mul_sum] at this
  omega

public theorem sum_piece36Count_mul_le {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j : ℕ) (Ps : Finset (Fin L.count)) (X : Fin L.count → ℕ) (M : ℕ)
    (hX : ∀ P ∈ Ps, X P ≤ M) :
    ∑ P ∈ Ps, piece36CallCount ctx L D j P * X P ≤
      piece36BaseCount ctx.σ * ∑ P ∈ Ps, X P + 3 * ctx.σ * M * (denseGroups L D).card := by
  set S : Fin L.count → ℕ := fun P ↦ ∑ t : Fin ctx.σ, denseBatchCount ctx L D j ((t : ℕ) + 1) P
  have step : ∀ P ∈ Ps, piece36CallCount ctx L D j P * X P ≤
      piece36BaseCount ctx.σ * X P + 3 * M * S P := by
    intro P hP
    have h1 := piece36CallCount_le ctx L D j P
    calc _ ≤ (piece36BaseCount ctx.σ + 3 * S P) * X P := Nat.mul_le_mul_right _ h1
      _ = piece36BaseCount ctx.σ * X P + 3 * S P * X P := by ring
      _ ≤ piece36BaseCount ctx.σ * X P + 3 * S P * M := by
          have := Nat.mul_le_mul_left (3 * S P) (hX P hP)
          omega
      _ = _ := by ring
  have hS : ∑ P ∈ Ps, S P ≤ ctx.σ * (denseGroups L D).card := by
    simp only [S]
    rw [sum_comm]
    calc _ ≤ ∑ _t : Fin ctx.σ, (denseGroups L D).card :=
          sum_le_sum fun t _ ↦ sum_card_denseBatches_le ctx L D j ((t : ℕ) + 1) hval Ps
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have := Nat.mul_le_mul_left (3 * M) hS
  calc _ ≤ piece36BaseCount ctx.σ * ∑ P ∈ Ps, X P + 3 * M * (ctx.σ * (denseGroups L D).card) := by
        omega
    _ = _ := by ring

public theorem sum_piece36_overhead_le {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ P ∈ Ps, piece36CallCount ctx L D j P * ((pieceGround74 ctx L P).card + n + 1) ≤
      piece36BaseCount ctx.σ * ∑ P ∈ Ps, ((pieceGround74 ctx L P).card + n + 1) +
        3 * ctx.σ * (2 * n + 1) * (denseGroups L D).card :=
  sum_piece36Count_mul_le ctx L D hval j Ps _ _ fun P _ ↦ by
    have := card_pieceGround_le ctx L P
    omega

public theorem sum_piece36_ground_le {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ P ∈ Ps, piece36CallCount ctx L D j P * (pieceGround74 ctx L P).card ≤
      piece36BaseCount ctx.σ * ∑ P ∈ Ps, (pieceGround74 ctx L P).card +
        3 * ctx.σ * n * (denseGroups L D).card :=
  sum_piece36Count_mul_le ctx L D hval j Ps _ _ fun P _ ↦ card_pieceGround_le ctx L P

end Count

section Table

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem hRoute36Calls_weight {β : Type*} [DecidableEq β]
    (w : RoundRowFamily → Fin n → ℕ) (τ : ℕ) (H : Finset (Fin n)) (bat : Fin n → β)
    (π : β → Fin n ≃ Fin n) (oP oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (fun f I _ _ ↦ ∑ v ∈ I, w f v) τ H bat π oP oS oC =
      2 * ∑ v ∈ H, w (.cumulative (τ - 1)) v + ∑ v ∈ H, w (.typed τ) v +
        ∑ v ∈ H, w (.cumulative τ) v := by
  unfold hRoute36Calls
  simp only [← sum_add_distrib]
  have h := sum_batches_eq H bat
    (fun _ v ↦ w (.cumulative (τ - 1)) v + w (.typed τ) v + w (.cumulative τ) v)
  rw [h]
  simp only [sum_add_distrib]
  ring

public theorem type36Calls_weight_eq (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (t : Fin ctx.σ) (ht : 0 < (t : ℕ)) (π : Option (Fin L.G) → Fin n ≃ Fin n)
    (w : RoundRowFamily → Fin n → ℕ) :
    type36Calls ctx L D u j p t π (fun f I _ _ ↦ ∑ v ∈ I, w f v) =
      ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, w .previousFull v +
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x, w (.cumulative ((t : ℕ) + 1 - 1)) v +
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y, w (.typed ((t : ℕ) + 1)) v +
        2 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, w (.cumulative ((t : ℕ) + 1 - 1)) v +
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, w (.typed ((t : ℕ) + 1)) v +
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, w (.cumulative ((t : ℕ) + 1)) v := by
  unfold type36Calls
  rw [ite_eq_left ht, hRoute36Calls_weight]
  ring

public theorem piece36Calls_weight_le (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) (w : RoundRowFamily → Fin n → ℕ) :
    piece36Calls ctx L D u j p π (fun f I _ _ ↦ ∑ v ∈ I, w f v) ≤
      callFamSum33 ctx.σ (fun f ↦ ∑ v ∈ L.piece p, w f v) := by
  classical
  have hsub : ∀ τ c, routeSet33 ctx L j τ p c ⊆ L.piece p :=
    fun τ c v hv ↦ ((mem_routeSet33 ctx L j τ p).mp hv).1
  have two : ∀ τ (c c' : RouteClass33) (g : Fin n → ℕ), c ≠ c' →
      ∑ v ∈ routeSet33 ctx L j τ p c, g v + ∑ v ∈ routeSet33 ctx L j τ p c', g v ≤
        ∑ v ∈ L.piece p, g v := by
    intro τ c c' g hcc
    rw [← sum_union ((route33_partition ctx L j τ p).2 c c' hcc)]
    exact sum_le_sum_of_subset (union_subset (hsub τ c) (hsub τ c'))
  have one : ∀ τ (c : RouteClass33) (g : Fin n → ℕ),
      ∑ v ∈ routeSet33 ctx L j τ p c, g v ≤ ∑ v ∈ L.piece p, g v :=
    fun τ c g ↦ sum_le_sum_of_subset (hsub τ c)
  unfold piece36Calls callFamSum33
  refine add_le_add (sum_le_sum fun t _ ↦ ?_) (sum_le_sum_of_subset inter_subset_left)
  have a1 : ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, w .previousFull v ≤
      ∑ v ∈ L.piece p, w .previousFull v := sum_le_sum_of_subset (filter_subset _ _)
  unfold typeFamSum33
  by_cases h0 : 0 < (t : ℕ)
  · rw [type36Calls_weight_eq ctx L D u j p t h0, ite_eq_left h0]
    have a2 := two ((t : ℕ) + 1) .x .h (w (.cumulative ((t : ℕ) + 1 - 1))) (by decide)
    have a3 := one ((t : ℕ) + 1) .h (w (.cumulative ((t : ℕ) + 1 - 1)))
    have a4 := two ((t : ℕ) + 1) .y .h (w (.typed ((t : ℕ) + 1))) (by decide)
    have a5 := one ((t : ℕ) + 1) .h (w (.cumulative ((t : ℕ) + 1)))
    beta_reduce
    omega
  · unfold type36Calls
    rw [ite_eq_right h0, ite_eq_right h0]
    exact add_le_add a1 (sum_le_sum_of_subset sdiff_subset)

public theorem callRows33_save_sub {σ : ℕ} (s : Fin (2 * σ + 1)) (j τ : ℕ) (p : Fin L.count) :
    callRows33 s (routeSet33 ctx L j τ p .h) ⊆ callRows33 s (L.piece p) :=
  map_subset_map.2 fun _ hv ↦ ((mem_routeSet33 ctx L j τ p).mp hv).1

public theorem sum_calls_q_le36 (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L,
        piece36Calls ctx L D u j P π (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) ≤
      n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
  have e : (fun f (I : Finset (Fin n)) (_ _ : Fin n ≃ Fin n) ↦ I.card * repQ31 ctx raw j f) =
      fun f I _ _ ↦ ∑ _v ∈ I, repQ31 ctx raw j f := by
    funext f I _ _
    rw [sum_const, smul_eq_mul]
  calc _ ≤ ∑ P ∈ selected35 ctx L,
        (L.piece P).card * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
        refine sum_le_sum fun P _ ↦ ?_
        rw [e]
        refine (piece36Calls_weight_le ctx L D u j P π fun f _ ↦ repQ31 ctx raw j f).trans_eq ?_
        simp only [sum_const, smul_eq_mul]
        exact (callFamSum33_map (AddMonoidHom.mulLeft (L.piece P).card) ctx.σ _).symm
    _ = (∑ P ∈ selected35 ctx L, (L.piece P).card) *
          callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (as31_sum_piece_card_le L _)

public theorem sum_calls_exc_le36 (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L,
        piece36Calls ctx L D u j P π (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) ≤
      callFamSum33 ctx.σ (excFam35 ctx L raw j) := by
  calc _ ≤ ∑ P ∈ selected35 ctx L,
        callFamSum33 ctx.σ (fun f ↦ ∑ v ∈ L.piece P, excCount33 ctx L raw j P f v) :=
        sum_le_sum fun P _ ↦
          piece36Calls_weight_le ctx L D u j P π fun f v ↦ excCount33 ctx L raw j P f v
    _ = _ := callFamSum33_sum _ _ _

end Table

section Runs

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem sum_two_routes_le (j τ : ℕ) (Ps : Finset (Fin L.count)) {c c' : RouteClass33}
    (hcc : c ≠ c') (f : RoundRowFamily) (ord : Fin n ≃ Fin n) :
    ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P c, ch31Runs ctx L j P f ord v +
        ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P c', ch31Runs ctx L j P f ord v ≤
      ∑ s, globalRuns33 ctx j f ord s := by
  classical
  rw [← sum_add_distrib]
  have e : ∀ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P c, ch31Runs ctx L j P f ord v +
      ∑ v ∈ routeSet33 ctx L j τ P c', ch31Runs ctx L j P f ord v =
      ∑ v ∈ routeSet33 ctx L j τ P c ∪ routeSet33 ctx L j τ P c', ch31Runs ctx L j P f ord v :=
    fun P _ ↦ (sum_union ((route33_partition ctx L j τ P).2 c c' hcc)).symm
  rw [sum_congr rfl e]
  exact ch33_runs_pieces_le ctx L j Ps _
    (fun P _ ↦ union_subset (fun v hv ↦ ((mem_routeSet33 ctx L j τ P).mp hv).1)
      (fun v hv ↦ ((mem_routeSet33 ctx L j τ P).mp hv).1)) univ (fun _ _ ↦ subset_univ _) f ord

public theorem sum_three_routes_le (j τ : ℕ) (Ps : Finset (Fin L.count)) (f : RoundRowFamily)
    (ord : Fin n ≃ Fin n) :
    ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P .x, ch31Runs ctx L j P f ord v +
        ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P .y, ch31Runs ctx L j P f ord v +
        ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P .h, ch31Runs ctx L j P f ord v ≤
      ∑ s, globalRuns33 ctx j f ord s := by
  classical
  rw [← sum_add_distrib, ← sum_add_distrib]
  have e : ∀ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j τ P .x, ch31Runs ctx L j P f ord v +
      ∑ v ∈ routeSet33 ctx L j τ P .y, ch31Runs ctx L j P f ord v +
      ∑ v ∈ routeSet33 ctx L j τ P .h, ch31Runs ctx L j P f ord v =
      ∑ v ∈ (routeSet33 ctx L j τ P .x ∪ routeSet33 ctx L j τ P .y) ∪ routeSet33 ctx L j τ P .h,
        ch31Runs ctx L j P f ord v := by
    intro P _
    have d := (route33_partition ctx L j τ P).2
    rw [sum_union (disjoint_union_left.2 ⟨d .x .h (by decide), d .y .h (by decide)⟩),
      sum_union (d .x .y (by decide))]
  rw [sum_congr rfl e]
  exact ch33_runs_pieces_le ctx L j Ps _
    (fun P _ ↦ union_subset (union_subset (fun v hv ↦ ((mem_routeSet33 ctx L j τ P).mp hv).1)
      (fun v hv ↦ ((mem_routeSet33 ctx L j τ P).mp hv).1))
      (fun v hv ↦ ((mem_routeSet33 ctx L j τ P).mp hv).1)) univ (fun _ _ ↦ subset_univ _) f ord

public theorem type36_runs_le (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ)
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L, type36Calls ctx L D u j P t π (runCharge36 ctx L j P) ≤
      src35A ctx L u j t + runsSearch33 ctx j u t + runsCumulative33 ctx j u t +
        3 * (if 0 < (t : ℕ) then runsCumulative33 ctx j u (prevType31 t) else 0) +
        hRunsRound ctx L D j t (selected35 ctx L) π := by
  classical
  set Ps := selected35 ctx L with hPs
  have hTM : ∀ P ∈ Ps, typedMembers33 ctx L ((t : ℕ) + 1) P ⊆ L.piece P :=
    fun P _ ↦ filter_subset _ _
  have hT1 : ∑ P ∈ Ps, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P,
      ch31Runs ctx L j P .previousFull (ordS33 ctx u j t) v ≤
      ∑ s ∈ typeCenters33 ctx t, globalRuns33 ctx j .previousFull (ordS33 ctx u j t) s :=
    ch33_runs_pieces_le ctx L j Ps _ hTM (typeCenters33 ctx t)
      (fun P _ v hv ↦ by
        simp only [typedMembers33, mem_filter] at hv
        simp only [typeCenters33, mem_filter, mem_univ, true_and]
        exact hv.2) .previousFull (ordS33 ctx u j t)
  have hsrc : ∑ P ∈ Ps, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P,
      ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v = src35A ctx L u j t := rfl
  have hsearch : runsSearch33 ctx j u t =
      ∑ s ∈ typeCenters33 ctx t, globalRuns33 ctx j .previousFull (ordS33 ctx u j t) s +
        ∑ s, globalRuns33 ctx j (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) s := rfl
  have hcum : runsCumulative33 ctx j u t =
      ∑ s, globalRuns33 ctx j (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) s := rfl
  by_cases h0 : 0 < (t : ℕ)
  · have e : ((prevType31 t : Fin ctx.σ) : ℕ) + 1 = (t : ℕ) + 1 - 1 := by
      simp only [prevType31]; omega
    have hprev : runsCumulative33 ctx j u (prevType31 t) =
        ∑ s, globalRuns33 ctx j (.cumulative ((t : ℕ) + 1 - 1))
          (ordC33 ctx u j (prevType31 t)) s := by
      unfold runsCumulative33 ordC33; rw [e]
    have hX : ∀ P, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .x,
        ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j t) v =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .x,
          ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
      fun P ↦ sum_congr rfl fun v hv ↦ ch31Runs_congr_clip ctx L j P _
        (route33_X_clip_eq ctx L j ((t : ℕ) + 1) P ((mem_routeSet33 ctx L j _ P).mp hv).2.2)
    have hY : ∀ P, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .y,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .y,
          ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
      fun P ↦ sum_congr rfl fun v hv ↦ ch31Runs_congr_clip ctx L j P _
        (route33_Y_clip_eq ctx L j ((t : ℕ) + 1) P ((mem_routeSet33 ctx L j _ P).mp hv).2.2)
    have hA := sum_two_routes_le ctx L j ((t : ℕ) + 1) Ps (c := .x) (c' := .h) (by decide)
      (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t))
    have hA2 : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
        ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t)) v ≤
        ∑ s, globalRuns33 ctx j (.cumulative ((t : ℕ) + 1 - 1))
          (ordC33 ctx u j (prevType31 t)) s :=
      ch33_runs_pieces_le ctx L j Ps _ (fun P _ v hv ↦ ((mem_routeSet33 ctx L j _ P).mp hv).1)
        univ (fun _ _ ↦ subset_univ _) _ _
    have hB := sum_two_routes_le ctx L j ((t : ℕ) + 1) Ps (c := .y) (c' := .h) (by decide)
      (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t)
    have hC := sum_three_routes_le ctx L j ((t : ℕ) + 1) Ps (.cumulative ((t : ℕ) + 1))
      (ordC33 ctx u j t)
    have hH : ∑ P ∈ Ps, batchRuns ctx L P j ((t : ℕ) + 1)
        (routeSet33 ctx L j ((t : ℕ) + 1) P .h) (batchOf L D) π =
        hRunsRound ctx L D j t Ps π := rfl
    simp only [type36Calls, ite_eq_left h0, hRoute36Calls_runs_eq]
    simp only [runCharge36, hX, hY, sum_add_distrib, ← mul_sum]
    omega
  · have e0 : (t : ℕ) = 0 := by omega
    have hD : ∑ P ∈ Ps, ∑ v ∈ L.piece P \ L.bd,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
          runsCumulative33 ctx j u t := by
      have eq : ∀ P, ∀ v, ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v =
          ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v := fun P v ↦
        ch31Runs_congr_clip ctx L j P (ordC33 ctx u j t) (by
          rw [e0]; exact (clipRow74_cum_one ctx L j P v).symm)
      simp only [eq]
      rw [hcum]
      exact ch33_runs_pieces_le ctx L j Ps _ (fun P _ ↦ sdiff_subset) univ
        (fun _ _ ↦ subset_univ _) _ _
    have hS : ∑ P ∈ Ps, ∑ v ∈ L.piece P \ L.bd,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v ≤
        ∑ s, globalRuns33 ctx j (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) s :=
      ch33_runs_pieces_le ctx L j Ps _ (fun P _ ↦ sdiff_subset) univ
        (fun _ _ ↦ subset_univ _) _ _
    simp only [type36Calls, ite_eq_right h0, runCharge36, sum_add_distrib]
    omega

public theorem piece36Runs_sum_le_sharp (u : Draws33 ctx) (j : Fin ctx.rounds)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L, piece36Runs ctx L D u j P π ≤
      4 * ordinaryRuns36 ctx j u +
        ∑ t : Fin ctx.σ, hRunsRound ctx L D j t (selected35 ctx L) (π t) +
        bdUpdates35 ctx L j := by
  classical
  have hP2s : ∑ P ∈ selected35 ctx L, ∑ v ∈ L.piece P ∩ L.bd,
      ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v ≤ runsInitial33 ctx j u :=
    ch33_runs_pieces_le ctx L j (selected35 ctx L) (fun P ↦ L.piece P ∩ L.bd)
      (fun _ _ ↦ inter_subset_left) univ (fun _ _ ↦ subset_univ _) .previousFull
      (prevOrder33 ctx u j)
  have hP2t := p2_target_le35 ctx L u j
  have hA := src35A_sum_le ctx L u j
  have hprev := ch33_sum_prev_le ctx (runsCumulative33 ctx j u)
  have hT := sum_le_sum (s := (univ : Finset (Fin ctx.σ)))
    fun t _ ↦ type36_runs_le ctx L D u j t (π t)
  simp only [sum_add_distrib, ← mul_sum] at hT
  unfold piece36Runs piece36Calls
  rw [sum_add_distrib, sum_comm]
  simp only [runCharge36, sum_add_distrib] at hT ⊢
  unfold ordinaryRuns36
  rw [sum_add_distrib]
  omega

public theorem piece36Runs_sum_le_four (u : Draws33 ctx) (j : Fin ctx.rounds)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L, piece36Runs ctx L D u j P π ≤
      4 * runs36 ctx L D j (selected35 ctx L) π u + bdUpdates35 ctx L j := by
  have h := piece36Runs_sum_le_sharp ctx L D u j π
  unfold runs36
  omega

public theorem piece36Runs_sum_le (u : Draws33 ctx) (j : Fin ctx.rounds)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L, piece36Runs ctx L D u j P π ≤
      5 * runs36 ctx L D j (selected35 ctx L) π u + bdUpdates35 ctx L j := by
  have h := piece36Runs_sum_le_four ctx L D u j π
  omega

end Runs

section Ledger

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem sum_piece36LegCost_le (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ P ∈ selected35 ctx L, piece36LegCost ctx L D raw u j P π ≤
      5 * runs36 ctx L D j (selected35 ctx L) π u + bdUpdates35 ctx L j +
        ∑ P ∈ selected35 ctx L, piece36CallCount ctx L D j P * (pieceGround74 ctx L P).card +
        n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
        callFamSum33 ctx.σ (excFam35 ctx L raw j) := by
  simp only [piece36LegCost_eq, sum_add_distrib]
  have h1 := piece36Runs_sum_le ctx L D u j π
  have h2 := sum_calls_q_le36 ctx L D raw u j π
  have h3 := sum_calls_exc_le36 ctx L D raw u j π
  omega

public theorem sum_piece36Conv_le (cg : ℕ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n)
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hval : L.Valid point Δ) :
    ∑ P ∈ selected35 ctx L, piece36Conv ctx L D cg raw u j P π ≤
      cg * (lg31 n + 1) * (5 * runs36 ctx L D j (selected35 ctx L) π u + bdUpdates35 ctx L j +
        piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card + n + 1) +
        3 * ctx.σ * (2 * n + 1) * (denseGroups L D).card +
        n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
        callFamSum33 ctx.σ (excFam35 ctx L raw j)) := by
  have eL : ∑ P ∈ selected35 ctx L, piece36Conv ctx L D cg raw u j P π =
      cg * (lg31 n + 1) * (∑ P ∈ selected35 ctx L, piece36LegCost ctx L D raw u j P π +
        ∑ P ∈ selected35 ctx L, piece36CallCount ctx L D j P * (n + 1)) := by
    simp only [piece36Conv_eq, ← mul_sum, sum_add_distrib]
  rw [eL]
  have h1 := sum_piece36LegCost_le ctx L D raw u j π
  have h2 := sum_piece36_overhead_le ctx L D hval j (selected35 ctx L)
  have e : ∑ P ∈ selected35 ctx L,
      piece36CallCount ctx L D j P * ((pieceGround74 ctx L P).card + n + 1) =
      ∑ P ∈ selected35 ctx L, piece36CallCount ctx L D j P * (pieceGround74 ctx L P).card +
        ∑ P ∈ selected35 ctx L, piece36CallCount ctx L D j P * (n + 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun P _ ↦ by ring
  apply Nat.mul_le_mul_left
  omega

end Ledger

end BeyondImp036Call

#print axioms BeyondImp036Call.hRoute36Calls_lin
#print axioms BeyondImp036Call.type36Calls_lin
#print axioms BeyondImp036Call.piece36Calls_lin
#print axioms BeyondImp036Call.hRoute36Calls_one
#print axioms BeyondImp036Call.type36Calls_one
#print axioms BeyondImp036Call.piece36Calls_one
#print axioms BeyondImp036Call.piece36LegCost_eq
#print axioms BeyondImp036Call.piece36Conv_eq
#print axioms BeyondImp036Call.hBatchCount_le
#print axioms BeyondImp036Call.card_pieceGround_le
#print axioms BeyondImp036Call.sum_hRoute36_overhead_le
#print axioms BeyondImp036Call.sum_type36Count_le
#print axioms BeyondImp036Call.piece36BaseCount_eq
#print axioms BeyondImp036Call.piece36CallCount_le
#print axioms BeyondImp036Call.sum_piece36Count_mul_le
#print axioms BeyondImp036Call.sum_piece36_overhead_le
#print axioms BeyondImp036Call.sum_piece36_ground_le
#print axioms BeyondImp036Call.hRoute36Calls_weight
#print axioms BeyondImp036Call.type36Calls_weight_eq
#print axioms BeyondImp036Call.piece36Calls_weight_le
#print axioms BeyondImp036Call.callRows33_save_sub
#print axioms BeyondImp036Call.sum_calls_q_le36
#print axioms BeyondImp036Call.sum_calls_exc_le36
#print axioms BeyondImp036Call.sum_two_routes_le
#print axioms BeyondImp036Call.sum_three_routes_le
#print axioms BeyondImp036Call.type36_runs_le
#print axioms BeyondImp036Call.piece36Runs_sum_le_sharp
#print axioms BeyondImp036Call.piece36Runs_sum_le_four
#print axioms BeyondImp036Call.piece36Runs_sum_le
#print axioms BeyondImp036Call.sum_piece36LegCost_le
#print axioms BeyondImp036Call.sum_piece36Conv_le
