module

public import BeyondImp036CallAudit
public import BeyondImp036OrderAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Ledger

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Charge BeyondImp033Bridge
  BeyondImp033Expect BeyondImp033Route BeyondImp033Q5 BeyondImp033Conv BeyondImp033Layout
  BeyondImp033Ord MeasureTheory UDG UDG.Ram UDG.Spec ProbabilityTheory
  BeyondImp033Ledger BeyondImp035Partition BeyondImp035Spec BeyondImp035Charge BeyondImp035Ledger
  BeyondImp036Partition BeyondImp036Runs BeyondImp036Call BeyondImp036Order
open scoped ENNReal

section Charge

variable {n : ℕ}

@[expose] public def denseOrdUnit36 (T : ℕ → ℕ) (cg n Δ : ℕ) : ℕ :=
  ordCost33 T n (Δ ^ 2) + cg * (Δ ^ 2 + n + 1)

@[expose] public noncomputable def views36Charge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) : ℕ :=
  views33Charge T cg ctx raw j + ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 T cg n ctx.Δ

@[expose] public noncomputable def round36Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  ∑ P ∈ selected35 ctx L, piece36Conv ctx L ctx.Δ cg raw u j P π +
    cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      bdUpdates35 ctx L j) +
    (K.Qg + K.Ag + K.cU) * ∑ P ∈ selected35 ctx L, piece36LegCost ctx L ctx.Δ raw u j P π +
    geoFix35 K ctx L + views36Charge K.T cg ctx L raw j

@[expose] public def denseUnit36 (K : RoundConsts74) (cg σ n Δ : ℕ) : ℕ :=
  3 * σ * (cg * (lg31 n + 1) * (n + 1) + round33Coef K cg n * n) + σ * denseOrdUnit36 K.T cg n Δ

@[expose] public noncomputable def roundDet36 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      bdUpdates35 ctx L j + (selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) +
    geoFix35 K ctx L +
    round33Coef K cg n * (bdUpdates35 ctx L j +
      piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    views33Det K.T cg ctx j + (denseGroups L ctx.Δ).card * denseUnit36 K cg ctx.σ n ctx.Δ

public theorem round36Charge_le_split (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n)
    {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ') :
    round36Charge K cg ctx L raw u j π ≤
      roundDet36 K cg ctx L j + 5 * round33Coef K cg n * runs36 ctx L ctx.Δ j (selected35 ctx L) π u +
        roundTab35 K cg ctx L raw j := by
  set S := selected35 ctx L
  set c := cg * (lg31 n + 1)
  set G := K.Qg + K.Ag + K.cU
  set A := ∑ P ∈ S, piece36LegCost ctx L ctx.Δ raw u j P π
  set B := ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P * (n + 1)
  set base := piece36BaseCount ctx.σ
  set d := (denseGroups L ctx.Δ).card
  set R := ∑ P ∈ S, (pieceGround74 ctx L P).card
  set q := callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f)
  set e := callFamSum33 ctx.σ (excFam35 ctx L raw j)
  set ru := runs36 ctx L ctx.Δ j S π u
  set bd := bdUpdates35 ctx L j
  have hconv : ∑ P ∈ S, piece36Conv ctx L ctx.Δ cg raw u j P π = c * (A + B) := by
    simp only [A, B, c, piece36Conv_eq, ← mul_sum, sum_add_distrib]
  have h1 : A ≤ 5 * ru + bd + ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P *
      (pieceGround74 ctx L P).card + n * q + e := sum_piece36LegCost_le ctx L ctx.Δ raw u j π
  have h2 : ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P * (pieceGround74 ctx L P).card ≤
      base * R + 3 * ctx.σ * n * d := sum_piece36_ground_le ctx L ctx.Δ hval j S
  have h3 : B ≤ base * (S.card * (n + 1)) + 3 * ctx.σ * (n + 1) * d := by
    have := sum_piece36Count_mul_le ctx L ctx.Δ hval j S (fun _ ↦ n + 1) (n + 1)
      (fun _ _ ↦ le_rfl)
    simpa only [sum_const, smul_eq_mul] using this
  have hA : A ≤ 5 * ru + bd + (base * R + 3 * ctx.σ * n * d) + n * q + e := by omega
  have hco : round33Coef K cg n = c + G := rfl
  calc round36Charge K cg ctx L raw u j π
      = (c + G) * A + c * B + c * ((ctx.σ + 1) * (n + 1) * (S.card + 1) + bd) + geoFix35 K ctx L +
          views33Det K.T cg ctx j + viewsUnit31 K.T cg n * viewsTab33 ctx raw j +
          ctx.σ * d * denseOrdUnit36 K.T cg n ctx.Δ := by
        unfold round36Charge views36Charge
        rw [hconv, views33Charge_eq]
        ring
    _ ≤ (c + G) * (5 * ru + bd + (base * R + 3 * ctx.σ * n * d) + n * q + e) +
          c * (base * (S.card * (n + 1)) + 3 * ctx.σ * (n + 1) * d) +
          c * ((ctx.σ + 1) * (n + 1) * (S.card + 1) + bd) + geoFix35 K ctx L +
          views33Det K.T cg ctx j + viewsUnit31 K.T cg n * viewsTab33 ctx raw j +
          ctx.σ * d * denseOrdUnit36 K.T cg n ctx.Δ := by
        gcongr
    _ = _ := by
        unfold roundDet36 roundTab35 denseUnit36
        rw [hco]
        ring

end Charge

section Loop

variable {n : ℕ}

public theorem ld36_expected_loop_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) {r : ℕ} (rpos : 0 < r) (le : r ≤ n)
    {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ')
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round36Charge K cg ctx L t u j (fun s b ↦ π s j b u))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hruns : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)) ≤ R) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundDet36 K cg ctx L j else 0) : ℕ) : ℝ) +
        5 * (round33Coef K cg n : ℝ) * R +
        (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have mono : ∀ (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx),
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) ≤
        ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundDet36 K cg ctx L j else 0) +
          5 * round33Coef K cg n * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then
              runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) +
          1 * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) := by
    intro t u
    rw [one_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact (hch t u j hj).trans (round36Charge_le_split K cg ctx L t u j _ hval)
    · simp
  show tableExp n r _ _ ≤ _
  refine (tableExp_mono fun t ↦ ENNReal.ofReal_le_ofReal (uavg_mono fun u ↦
    (Nat.cast_le (α := ℝ)).mpr (mono t u))).trans ?_
  have Y0 : 0 ≤ (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r :=
    mul_nonneg (Nat.cast_nonneg _) (roundTabBound33_nonneg K cg ctx.σ hn (by exact_mod_cast rpos))
  have hX : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun _ ↦ ENNReal.ofReal
      (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)))) ≤
      ENNReal.ofReal R := by
    rw [tableExp_const]
    exact ENNReal.ofReal_le_ofReal hruns
  have hY : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
    have e : (fun t ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) =
        fun t ↦ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          (roundTab35 K cg ctx L t j : ℝ≥0∞) else 0) := by
      funext t
      rw [Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [e, tableExp_sum]
    calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) else 0) := by
          refine sum_le_sum fun j _ ↦ ?_
          by_cases h : (j : ℕ) < ctx.activeRounds
          · simp only [h, ↓reduceIte]
            exact tableExp_roundTab35_le K cg ctx L hn rpos le j
          · simp [h, tableExp]
      _ ≤ (ctx.activeRounds : ℝ≥0∞) * ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) :=
          pd31_count_le _ _ _
      _ = _ := natCast_mul_ofReal _ _
  refine (pd31_tableExp_affine_le n r _ _ (5 * round33Coef K cg n) 1
    (fun _ u ↦ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0))
    (fun t ↦ ∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0)) hR0 Y0 hX hY).trans
    (le_of_eq ?_)
  push_cast
  ring_nf

end Loop

section Explicit

variable {n : ℕ}

@[expose] public noncomputable def detRoundNat36 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      (selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) +
    ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg + (selected35 ctx L).card * K.c5) +
    round33Coef K cg n *
      (piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    ((3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) + viewsUnit31 K.T cg n * (3 * ctx.σ + 2) +
      cg * (n + 1) + cg * (ctx.σ + 1)) +
    (denseGroups L ctx.Δ).card * denseUnit36 K cg ctx.σ n ctx.Δ

public theorem roundDet36_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) :
    roundDet36 K cg ctx L j ≤
      detRoundNat36 K cg ctx L + (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates35 ctx L j := by
  have hv : views33Det K.T cg ctx j ≤ (3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) +
      viewsUnit31 K.T cg n * (3 * ctx.σ + 2) + cg * (n + 1) + cg * (ctx.σ + 1) := by
    have hc := as31_card_roundFams_le ctx
    have ho : views33OrderCount ctx.σ j ≤ 3 * ctx.σ + 1 := by
      unfold views33OrderCount; split_ifs <;> omega
    have hc2 : (roundFams31 ctx).card + 1 ≤ 3 * ctx.σ + 2 := by omega
    unfold views33Det
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ho)
      (Nat.mul_le_mul_left _ hc2)) le_rfl) le_rfl
  have hg := geoFix35_le K ctx L
  calc roundDet36 K cg ctx L j =
        cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
          (selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) + geoFix35 K ctx L +
        round33Coef K cg n *
          (piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
        views33Det K.T cg ctx j + (denseGroups L ctx.Δ).card * denseUnit36 K cg ctx.σ n ctx.Δ +
        (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates35 ctx L j := by
        unfold roundDet36; ring
    _ ≤ _ := by unfold detRoundNat36; gcongr

public theorem sum_roundDet36_le_nat (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then roundDet36 K cg ctx L j else 0) ≤
      ctx.activeRounds * detRoundNat36 K cg ctx L +
        (cg * (lg31 n + 1) + round33Coef K cg n) * (n * L.bd.card) := by
  set m := cg * (lg31 n + 1) + round33Coef K cg n
  calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        detRoundNat36 K cg ctx L + m * bdUpdates35 ctx L j else 0) :=
        sum_le_sum fun j _ ↦ by
          split_ifs
          · exact roundDet36_le K cg ctx L j
          · exact le_rfl
    _ = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then detRoundNat36 K cg ctx L
          else 0) + m * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            bdUpdates35 ctx L j else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ ≤ _ := Nat.add_le_add (as31_sum_ite_const_le _ _ _)
        (Nat.mul_le_mul_left _ (sum_bdUpdates35_le ctx L))

@[expose] public noncomputable def roundDetAffine36 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (x y : ℝ) : ℝ :=
  (cg : ℝ) * ((lg31 n : ℝ) + 1) *
      (((ctx.σ : ℝ) + 1) * ((n : ℝ) + 1) * (x + 1) +
        x * ((piece36BaseCount ctx.σ : ℝ) * ((n : ℝ) + 1))) +
    (ctx.σ : ℝ) * ((25 * (K.Qg : ℝ) + 7000 + K.cU) * n + n * K.Kg + x * K.c5) +
    (round33Coef K cg n : ℝ) * ((piece36BaseCount ctx.σ : ℝ) * y) +
    ((3 * (ctx.σ : ℝ) + 1) * ((ctx.Δ : ℝ) ^ 2 * (2 * (K.T n : ℝ) + 671 * ((n : ℝ) + 1) + 48) +
        90 * ((n : ℝ) + 1) + cg) +
      (viewsUnit31 K.T cg n : ℝ) * (3 * (ctx.σ : ℝ) + 2) + (cg : ℝ) * ((n : ℝ) + 1) +
      (cg : ℝ) * ((ctx.σ : ℝ) + 1))

@[expose] public noncomputable def roundDetBound36 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) : ℝ :=
  largeFactor35 n *
      roundDetAffine36 K cg ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) +
    (ctx.Δ : ℝ) ^ 2 * (denseUnit36 K cg ctx.σ n ctx.Δ : ℝ)

public theorem roundDetAffine36_mono (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    roundDetAffine36 K cg ctx x y ≤ roundDetAffine36 K cg ctx x' y' := by
  unfold roundDetAffine36
  gcongr

public theorem roundDetAffine36_scale (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    {H : ℝ} (hH : 1 ≤ H) (x y : ℝ) :
    roundDetAffine36 K cg ctx (H * x) (H * y) ≤ H * roundDetAffine36 K cg ctx x y := by
  have e : H * roundDetAffine36 K cg ctx x y - roundDetAffine36 K cg ctx (H * x) (H * y) =
      (H - 1) * roundDetAffine36 K cg ctx 0 0 := by
    unfold roundDetAffine36
    ring
  have h0 : 0 ≤ roundDetAffine36 K cg ctx 0 0 := by
    unfold roundDetAffine36
    positivity
  have := mul_nonneg (sub_nonneg.mpr hH) h0
  linarith

public theorem detRoundNat36_eq_affine (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    (detRoundNat36 K cg ctx L : ℝ) = roundDetAffine36 K cg ctx ((selected35 ctx L).card : ℝ)
      (∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card : ℝ)) +
      ((denseGroups L ctx.Δ).card : ℝ) * (denseUnit36 K cg ctx.σ n ctx.Δ : ℝ) := by
  unfold detRoundNat36 roundDetAffine36
  rw [BeyondImp033Ledger.ordCost33_eq]
  push_cast
  ring

public theorem detRoundNat36_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hΔ : 0 < ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    (detRoundNat36 K cg ctx L : ℝ) ≤ roundDetBound36 K cg ctx := by
  have hL := selected35_card_le_real ctx L hΔ hB
  have hS := selected35_ground_sum_le_real ctx L hΔ hB
  have hd : ((denseGroups L ctx.Δ).card : ℝ) ≤ (ctx.Δ : ℝ) ^ 2 := by
    exact_mod_cast (card_denseGroups_lt L hΔ).le
  have hA := (roundDetAffine36_mono K cg ctx hL hS).trans
    (roundDetAffine36_scale K cg ctx (one_le_largeFactor35 n) _ _)
  have hD := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (denseUnit36 K cg ctx.σ n ctx.Δ))
  rw [detRoundNat36_eq_affine, roundDetBound36]
  linarith

@[expose] public noncomputable def ledgerBound36 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℝ) : ℝ :=
  5 * (ctx.Δ : ℝ) * (roundDetBound36 K cg ctx + roundTabBound33 K cg ctx.σ n r) +
    ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
    5 * (round33Coef K cg n : ℝ) * runsBound36 ctx.σ n ctx.Δ

public theorem runsBound36_nonneg (σ n D : ℕ) : 0 ≤ runsBound36 σ n D := by
  have l0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have a0 : 0 ≤ (n : ℝ) * ((D : ℝ) + 1) ^ 7 +
      (n : ℝ) ^ 2 * ((Nat.log 2 (D ^ 2) : ℝ) + 1) / ((D : ℝ) + 1) := by positivity
  have b0 : 0 ≤ (288 * (BeyondImp036Anchor.anchorConst 81 : ℝ) + 115272) * n * (D : ℝ) ^ 9 :=
    by positivity
  have c0 : 0 ≤ 528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D := by
    have : 0 ≤ 528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) :=
      mul_nonneg (by positivity) l0
    exact div_nonneg this (Nat.cast_nonneg _)
  unfold runsBound36 ordinaryBound36 hRunsBound36
  have d0 : 0 ≤ 600000 * Real.log ((n : ℝ) + 2) := mul_nonneg (by norm_num) l0
  have e0 : 0 ≤ 3 * (n : ℝ) * (5 * D + 1) := by positivity
  have f0 := mul_nonneg d0 a0
  have g0 := add_nonneg b0 c0
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg f0 e0))
    (mul_nonneg (Nat.cast_nonneg _) g0)

public theorem ld36_ledger_le_of_runs (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ') {r : ℕ} (rpos : 0 < r)
    (le : r ≤ n) (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round36Charge K cg ctx L t u j (fun s b ↦ π s j b u))
    (hruns : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)) ≤
      runsBound36 ctx.σ n ctx.Δ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ledgerBound36 K cg ctx L r) := by
  refine (ld36_expected_loop_le K cg ctx L hn rpos le hval π ch hch
    (runsBound36_nonneg ctx.σ n ctx.Δ) hruns).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hD : ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      roundDet36 K cg ctx L j else 0) : ℕ) : ℝ) ≤
      (ctx.activeRounds : ℝ) * (detRoundNat36 K cg ctx L : ℝ) +
        ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    have := sum_roundDet36_le_nat K cg ctx L
    exact_mod_cast this
  have hc := detRoundNat36_le K cg ctx L (by omega) hB
  have hc0 : (0 : ℝ) ≤ (detRoundNat36 K cg ctx L : ℝ) := Nat.cast_nonneg _
  have ht0 := roundTabBound33_nonneg K cg ctx.σ hn (r := (r : ℝ)) (by exact_mod_cast rpos)
  have h1 : (ctx.activeRounds : ℝ) * (detRoundNat36 K cg ctx L : ℝ) ≤
      5 * ctx.Δ * roundDetBound36 K cg ctx := mul_le_mul hA hc hc0 (by positivity)
  have h2 : (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r ≤
      5 * ctx.Δ * roundTabBound33 K cg ctx.σ n r := mul_le_mul_of_nonneg_right hA ht0
  unfold ledgerBound36
  linarith

public theorem ld36_ledger_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ)
    {r : ℕ} (rpos : 0 < r) (le : r ≤ n)
    (padS : Fin ctx.σ → ℕ → Draws33 ctx → List (Fin n))
    (padD : Fin ctx.σ → ℕ → Fin L.G → Draws33 ctx → List (Fin n))
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round36Charge K cg ctx L t u j (fun s b ↦
        pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j b u)) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ledgerBound36 K cg ctx L r) := by
  set π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n :=
    fun s ↦ pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) with hπ
  have hruns := uavg_activeRuns36_le ctx L hn hΔ hval (fun _ ↦ selected35 ctx L) π
    (fun s j _ u ↦ pi36_hsp ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j u)
    (fun s j _ g h u ↦ pi36_hde ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j g h u)
  exact ld36_ledger_le_of_runs K cg ctx L hn hΔ hB hval rpos le π ch hch hruns

public theorem ld36_ledger_le_rho (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ)
    (hρ : ctx.Δ ^ 2 ≤ n)
    (padS : Fin ctx.σ → ℕ → Draws33 ctx → List (Fin n))
    (padD : Fin ctx.σ → ℕ → Fin L.G → Draws33 ctx → List (Fin n))
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round36Charge K cg ctx L t u j (fun s b ↦
        pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j b u)) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
        (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ledgerBound36 K cg ctx L ((ctx.Δ : ℝ) ^ 2)) := by
  rw [show ((ctx.Δ : ℝ) ^ 2) = ((ctx.Δ ^ 2 : ℕ) : ℝ) by push_cast; ring]
  exact ld36_ledger_le K cg ctx L hn hΔ hB hval (r := ctx.Δ ^ 2) (by positivity) hρ padS padD ch
    hch

end Explicit

end BeyondImp036Ledger

#print axioms BeyondImp036Ledger.round36Charge_le_split
#print axioms BeyondImp036Ledger.ld36_expected_loop_le
#print axioms BeyondImp036Ledger.roundDet36_le
#print axioms BeyondImp036Ledger.sum_roundDet36_le_nat
#print axioms BeyondImp036Ledger.roundDetAffine36_mono
#print axioms BeyondImp036Ledger.roundDetAffine36_scale
#print axioms BeyondImp036Ledger.detRoundNat36_eq_affine
#print axioms BeyondImp036Ledger.detRoundNat36_le
#print axioms BeyondImp036Ledger.runsBound36_nonneg
#print axioms BeyondImp036Ledger.ld36_ledger_le_of_runs
#print axioms BeyondImp036Ledger.ld36_ledger_le
#print axioms BeyondImp036Ledger.ld36_ledger_le_rho
