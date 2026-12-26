module

public import BeyondImp036LedgerAudit
public import BeyondImp036AsympAudit
public import BeyondImp037HRunsAudit
public import BeyondImp037ConvMathAudit
public import BeyondImp037SmallPatternAudit
public import BeyondImp037ParamAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Ledger

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Charge BeyondImp033Bridge
  BeyondImp033Expect BeyondImp033Route BeyondImp033Q5 BeyondImp033Conv BeyondImp033Layout
  BeyondImp033Ord MeasureTheory UDG UDG.Ram UDG.Spec ProbabilityTheory
  BeyondImp033Ledger BeyondImp035Partition BeyondImp035Spec BeyondImp035Charge BeyondImp035Ledger
  BeyondImp036Partition BeyondImp036Runs BeyondImp036Call BeyondImp036Order BeyondImp036Ledger
  BeyondImp037HRuns BeyondImp037ConvMath
open scoped ENNReal

section Charge

variable {n : ℕ}

@[expose] public noncomputable def legPieceCost37 (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) : ℕ :=
  (pieceGround74 ctx L p).card + ∑ v ∈ I, ch31Runs ctx L j p f so v +
    ∑ v ∈ I, ch31Runs ctx L j p f ta v

public theorem legPieceCost37_eq (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    legPieceCost37 ctx L j p f I so ta =
      (pieceGround74 ctx L p).card + runCharge36 ctx L j p f I so ta := by
  unfold legPieceCost37 runCharge36
  ring

public theorem legPieceCost33_eq_add (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    legPieceCost33 ctx L raw j p f I so ta =
      legPieceCost37 ctx L j p f I so ta +
        (I.card * repQ31 ctx raw j f + ∑ v ∈ I, excCount33 ctx L raw j p f v) := by
  unfold legPieceCost33 legPieceCost37
  ring

@[expose] public noncomputable def conv37Charge (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily)
    (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) : ℕ :=
  cg * (lg31 n + 1) ^ c * (1 + n + legPieceCost37 ctx L j p f I so ta)

public theorem conv37_work_le (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n)
    (I : Finset (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (H : ℕ) (hH : I.card ≤ 2 ^ H)
    (hI : I ⊆ L.piece p)
    (hcan : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    treeRecords (selRows (cs33 L I) rowIn) H +
        totalVisits (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)) ≤
      (6 * H + 3) * (1 + legPieceCost37 ctx L j p f I so ta) := by
  obtain ⟨-, h4, h6, -⟩ := conv37_math_spec35 ctx L (fun _ ↦ false) j p f so ta I rowIn H hH hI
    hcan hloc
  unfold legPieceCost37
  set R := (pieceGround74 ctx L p).card
  set a := ∑ v ∈ I, ch31Runs ctx L j p f so v
  set b := ∑ v ∈ I, ch31Runs ctx L j p f ta v
  have e : (6 * H + 3) * (1 + (R + a + b)) =
      2 * (H + 1) * a + (R + 1 + 4 * H * b) + ((6 * H + 2) * R + (4 * H + 1) * a +
        (2 * H + 3) * b + 6 * H + 2) := by ring
  rw [e]
  omega

@[expose] public noncomputable def piece37LegCost (ctx : Section74Context n) (L : StaticData74 n)
    (D : ℕ) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  piece36Calls ctx L D u j p π fun f I so ta ↦ legPieceCost37 ctx L j p f I so ta

@[expose] public noncomputable def piece37Conv (ctx : Section74Context n) (L : StaticData74 n)
    (D cg c : ℕ) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  piece36Calls ctx L D u j p π fun f I so ta ↦ conv37Charge cg c ctx L j p f I so ta

public theorem piece37LegCost_eq (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece37LegCost ctx L D u j p π =
      piece36CallCount ctx L D j p * (pieceGround74 ctx L p).card + piece36Runs ctx L D u j p π := by
  have h := piece36Calls_lin ctx L D u j p π (pieceGround74 ctx L p).card 1 (fun _ _ _ _ ↦ 1)
    (runCharge36 ctx L j p)
  have e0 : (fun f I so ta ↦ legPieceCost37 ctx L j p f I so ta) =
      fun f I so ta ↦ (pieceGround74 ctx L p).card * 1 + 1 * runCharge36 ctx L j p f I so ta := by
    funext f I so ta
    rw [legPieceCost37_eq]
    ring
  unfold piece37LegCost piece36Runs
  rw [e0, h, piece36Calls_one]
  ring

public theorem piece37Conv_eq (ctx : Section74Context n) (L : StaticData74 n) (D cg c : ℕ)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece37Conv ctx L D cg c u j p π =
      cg * (lg31 n + 1) ^ c *
        (piece37LegCost ctx L D u j p π + piece36CallCount ctx L D j p * (n + 1)) := by
  have h := piece36Calls_lin ctx L D u j p π (cg * (lg31 n + 1) ^ c)
    (cg * (lg31 n + 1) ^ c * (n + 1))
    (fun f I so ta ↦ legPieceCost37 ctx L j p f I so ta) (fun _ _ _ _ ↦ 1)
  have e0 : (fun f I so ta ↦ conv37Charge cg c ctx L j p f I so ta) =
      fun f I so ta ↦ cg * (lg31 n + 1) ^ c * legPieceCost37 ctx L j p f I so ta +
        cg * (lg31 n + 1) ^ c * (n + 1) * 1 := by
    funext f I so ta
    unfold conv37Charge
    ring
  unfold piece37Conv
  rw [e0, h, piece36Calls_one]
  unfold piece37LegCost
  ring

@[expose] public def views37Det (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n) (j : ℕ) : ℕ :=
  views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) + cg * (n + 1) + cg * (ctx.σ + 1)

@[expose] public noncomputable def views37Charge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  views37Det T cg ctx j + ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 T cg n ctx.Δ

@[expose] public noncomputable def vw33RepCharge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  ∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) +
    repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ)) (repQ31 ctx raw j (.cumulative ctx.σ))

public theorem views36Charge_eq_add (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) :
    views36Charge T cg ctx L raw j = views37Charge T cg ctx L j + vw33RepCharge T cg ctx raw j := by
  unfold views36Charge views33Charge views37Charge views37Det vw33RepCharge
  ring

public theorem vw33RepCharge_eq (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) :
    vw33RepCharge T cg ctx raw j =
      viewsUnit31 T cg n * viewsTab33 ctx raw j +
        viewsUnit31 T cg n * ((roundFams31 ctx).card + 1) := by
  have e : ∀ Z q, repCharge31 T cg n Z q = viewsUnit31 T cg n * (Z + q) + viewsUnit31 T cg n := by
    intro Z q; unfold repCharge31 viewsUnit31; ring
  unfold vw33RepCharge viewsTab33
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  ring

@[expose] public def round37Coef (K : RoundConsts74) (cg c n : ℕ) : ℕ :=
  cg * (lg31 n + 1) ^ c + (K.Qg + K.Ag + K.cU)

@[expose] public noncomputable def round37Charge (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  ∑ P ∈ selected35 ctx L, piece37Conv ctx L ctx.Δ cg c u j P π +
    cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      bdUpdates35 ctx L j) +
    (K.Qg + K.Ag + K.cU) * ∑ P ∈ selected35 ctx L, piece37LegCost ctx L ctx.Δ u j P π +
    geoFix35 K ctx L + views37Charge K.T cg ctx L j

public theorem round37Charge_one_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    round37Charge K cg 1 ctx L u j π ≤ round36Charge K cg ctx L raw u j π := by
  have hleg : ∀ P ∈ selected35 ctx L, piece37LegCost ctx L ctx.Δ u j P π ≤
      piece36LegCost ctx L ctx.Δ raw u j P π := by
    intro P _
    have h := piece36Calls_lin ctx L ctx.Δ u j P π 1 1
      (fun f I so ta ↦ legPieceCost37 ctx L j P f I so ta)
      (fun f I _ _ ↦ I.card * repQ31 ctx raw j f + ∑ v ∈ I, excCount33 ctx L raw j P f v)
    have e0 : (fun f I so ta ↦ legPieceCost33 ctx L raw j P f I so ta) =
        fun f I so ta ↦ 1 * legPieceCost37 ctx L j P f I so ta +
          1 * (I.card * repQ31 ctx raw j f + ∑ v ∈ I, excCount33 ctx L raw j P f v) := by
      funext f I so ta
      rw [legPieceCost33_eq_add]
      ring
    unfold piece36LegCost piece37LegCost
    rw [e0, h]
    omega
  have hconv : ∀ P ∈ selected35 ctx L, piece37Conv ctx L ctx.Δ cg 1 u j P π ≤
      piece36Conv ctx L ctx.Δ cg raw u j P π := by
    intro P hP
    rw [piece37Conv_eq, piece36Conv_eq, pow_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hleg P hP) _)
  have hv := views36Charge_eq_add K.T cg ctx L raw j
  unfold round37Charge round36Charge
  have s1 := sum_le_sum hconv
  have s2 := sum_le_sum hleg
  have s3 := Nat.mul_le_mul_left (K.Qg + K.Ag + K.cU) s2
  omega

@[expose] public def denseUnit37 (K : RoundConsts74) (cg c σ n Δ : ℕ) : ℕ :=
  3 * σ * (cg * (lg31 n + 1) ^ c * (n + 1) + round37Coef K cg c n * n) +
    σ * denseOrdUnit36 K.T cg n Δ

@[expose] public noncomputable def roundDet37 (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      bdUpdates35 ctx L j) +
    cg * (lg31 n + 1) ^ c * ((selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) +
    geoFix35 K ctx L +
    round37Coef K cg c n * (bdUpdates35 ctx L j +
      piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    views37Det K.T cg ctx j + (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ

public theorem round37Charge_le_split (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n)
    {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ') :
    round37Charge K cg c ctx L u j π ≤
      roundDet37 K cg c ctx L j +
        5 * round37Coef K cg c n * runs36 ctx L ctx.Δ j (selected35 ctx L) π u := by
  set S := selected35 ctx L
  set κ := cg * (lg31 n + 1) ^ c
  set G := K.Qg + K.Ag + K.cU
  set A := ∑ P ∈ S, piece37LegCost ctx L ctx.Δ u j P π
  set B := ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P * (n + 1)
  set base := piece36BaseCount ctx.σ
  set d := (denseGroups L ctx.Δ).card
  set R := ∑ P ∈ S, (pieceGround74 ctx L P).card
  set ru := runs36 ctx L ctx.Δ j S π u
  set bd := bdUpdates35 ctx L j
  have hconv : ∑ P ∈ S, piece37Conv ctx L ctx.Δ cg c u j P π = κ * (A + B) := by
    simp only [A, B, κ, piece37Conv_eq, ← mul_sum, sum_add_distrib]
  have hA0 : A = ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P * (pieceGround74 ctx L P).card +
      ∑ P ∈ S, piece36Runs ctx L ctx.Δ u j P π := by
    simp only [A, piece37LegCost_eq, sum_add_distrib]
  have h1 : ∑ P ∈ S, piece36Runs ctx L ctx.Δ u j P π ≤ 5 * ru + bd :=
    piece36Runs_sum_le ctx L ctx.Δ u j π
  have h2 : ∑ P ∈ S, piece36CallCount ctx L ctx.Δ j P * (pieceGround74 ctx L P).card ≤
      base * R + 3 * ctx.σ * n * d := sum_piece36_ground_le ctx L ctx.Δ hval j S
  have h3 : B ≤ base * (S.card * (n + 1)) + 3 * ctx.σ * (n + 1) * d := by
    have := sum_piece36Count_mul_le ctx L ctx.Δ hval j S (fun _ ↦ n + 1) (n + 1)
      (fun _ _ ↦ le_rfl)
    simpa only [sum_const, smul_eq_mul] using this
  have hA : A ≤ 5 * ru + bd + (base * R + 3 * ctx.σ * n * d) := by omega
  have hco : round37Coef K cg c n = κ + G := rfl
  calc round37Charge K cg c ctx L u j π
      = (κ + G) * A + κ * B + cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * (S.card + 1) + bd) +
          geoFix35 K ctx L + views37Det K.T cg ctx j +
          ctx.σ * d * denseOrdUnit36 K.T cg n ctx.Δ := by
        unfold round37Charge views37Charge
        rw [hconv]
        ring
    _ ≤ (κ + G) * (5 * ru + bd + (base * R + 3 * ctx.σ * n * d)) +
          κ * (base * (S.card * (n + 1)) + 3 * ctx.σ * (n + 1) * d) +
          cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * (S.card + 1) + bd) +
          geoFix35 K ctx L + views37Det K.T cg ctx j +
          ctx.σ * d * denseOrdUnit36 K.T cg n ctx.Δ := by
        gcongr
    _ = _ := by
        unfold roundDet37 denseUnit37
        rw [hco]
        ring

end Charge

section Loop

variable {n : ℕ}

public theorem ld37_loop_le (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ')
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦ π s j b u))
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) ≤
      ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then roundDet37 K cg c ctx L j else 0) +
        5 * round37Coef K cg c n * ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then
            runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · exact (hch t u j hj).trans (round37Charge_le_split K cg c ctx L u j _ hval)
  · simp

public theorem ld37_expected_loop_le (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) {point : Fin n → ℝ × ℝ} {Δ' : ℕ}
    (hval : L.Valid point Δ')
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦ π s j b u))
    {R : ℝ}
    (hruns : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)) ≤ R)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
      ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundDet37 K cg c ctx L j else 0) : ℕ) : ℝ) +
        5 * (round37Coef K cg c n : ℝ) * R := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  set Dd : ℕ := ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
    roundDet37 K cg c ctx L j else 0)
  set ru : Draws33 ctx → ℕ := fun u ↦ ∑ j : Fin ctx.rounds,
    (if (j : ℕ) < ctx.activeRounds then
      runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0)
  have hco : (0 : ℝ) ≤ 5 * (round37Coef K cg c n : ℝ) := by positivity
  calc uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))
      ≤ uavg (fun u : Draws33 ctx ↦ (Dd : ℝ) + 5 * (round37Coef K cg c n : ℝ) * (ru u : ℝ)) := by
        refine uavg_mono fun u ↦ ?_
        have h := ld37_loop_le K cg c ctx L hval π ch hch t u
        have h' : ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) :
            ℕ) : ℝ) ≤ ((Dd + 5 * round37Coef K cg c n * ru u : ℕ) : ℝ) := by exact_mod_cast h
        exact h'.trans (le_of_eq (by push_cast; ring))
    _ = (Dd : ℝ) + 5 * (round37Coef K cg c n : ℝ) * uavg (fun u ↦ (ru u : ℝ)) := by
        rw [uavg_add, uavg_const, uavg_mul_left]
    _ ≤ (Dd : ℝ) + 5 * (round37Coef K cg c n : ℝ) * R := by
        gcongr

public theorem ld37_expected_loop_le_tab (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (r : ℕ) {point : Fin n → ℝ × ℝ} {Δ' : ℕ}
    (hval : L.Valid point Δ')
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦ π s j b u))
    {R : ℝ}
    (hruns : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)) ≤ R) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundDet37 K cg c ctx L j else 0) : ℕ) : ℝ) +
        5 * (round37Coef K cg c n : ℝ) * R) := by
  show tableExp n r _ _ ≤ _
  refine (tableExp_mono fun t ↦ ENNReal.ofReal_le_ofReal
    (ld37_expected_loop_le K cg c ctx L hn hval π ch hch hruns t)).trans ?_
  rw [tableExp_const]

end Loop

section Explicit

variable {n : ℕ}

@[expose] public noncomputable def detRoundNat37 (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)) +
    cg * (lg31 n + 1) ^ c * ((selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) +
    ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg + (selected35 ctx L).card * K.c5) +
    round37Coef K cg c n *
      (piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    ((3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) + cg * (n + 1) + cg * (ctx.σ + 1)) +
    (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ

public theorem roundDet37_le (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) :
    roundDet37 K cg c ctx L j ≤
      detRoundNat37 K cg c ctx L +
        (cg * (lg31 n + 1) + round37Coef K cg c n) * bdUpdates35 ctx L j := by
  have hv : views37Det K.T cg ctx j ≤ (3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) +
      cg * (n + 1) + cg * (ctx.σ + 1) := by
    have ho : views33OrderCount ctx.σ j ≤ 3 * ctx.σ + 1 := by
      unfold views33OrderCount; split_ifs <;> omega
    unfold views37Det
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ho) le_rfl) le_rfl
  have hg := geoFix35_le K ctx L
  calc roundDet37 K cg c ctx L j =
        cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)) +
          cg * (lg31 n + 1) ^ c *
            ((selected35 ctx L).card * (piece36BaseCount ctx.σ * (n + 1))) +
          geoFix35 K ctx L +
          round37Coef K cg c n *
            (piece36BaseCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
          views37Det K.T cg ctx j + (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ +
          (cg * (lg31 n + 1) + round37Coef K cg c n) * bdUpdates35 ctx L j := by
        unfold roundDet37; ring
    _ ≤ _ := by unfold detRoundNat37; gcongr

public theorem sum_roundDet37_le_nat (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then roundDet37 K cg c ctx L j else 0) ≤
      ctx.activeRounds * detRoundNat37 K cg c ctx L +
        (cg * (lg31 n + 1) + round37Coef K cg c n) * (n * L.bd.card) := by
  set m := cg * (lg31 n + 1) + round37Coef K cg c n
  calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        detRoundNat37 K cg c ctx L + m * bdUpdates35 ctx L j else 0) :=
        sum_le_sum fun j _ ↦ by
          split_ifs
          · exact roundDet37_le K cg c ctx L j
          · exact le_rfl
    _ = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then detRoundNat37 K cg c ctx L
          else 0) + m * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            bdUpdates35 ctx L j else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ ≤ _ := Nat.add_le_add (as31_sum_ite_const_le _ _ _)
        (Nat.mul_le_mul_left _ (sum_bdUpdates35_le ctx L))

@[expose] public noncomputable def roundDetAffine37 (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) (x y : ℝ) : ℝ :=
  (cg : ℝ) * ((lg31 n : ℝ) + 1) * (((ctx.σ : ℝ) + 1) * ((n : ℝ) + 1) * (x + 1)) +
    (cg : ℝ) * ((lg31 n : ℝ) + 1) ^ c * (x * ((piece36BaseCount ctx.σ : ℝ) * ((n : ℝ) + 1))) +
    (ctx.σ : ℝ) * ((25 * (K.Qg : ℝ) + 7000 + K.cU) * n + n * K.Kg + x * K.c5) +
    (round37Coef K cg c n : ℝ) * ((piece36BaseCount ctx.σ : ℝ) * y) +
    ((3 * (ctx.σ : ℝ) + 1) * ((ctx.Δ : ℝ) ^ 2 * (2 * (K.T n : ℝ) + 671 * ((n : ℝ) + 1) + 48) +
        90 * ((n : ℝ) + 1) + cg) +
      (cg : ℝ) * ((n : ℝ) + 1) + (cg : ℝ) * ((ctx.σ : ℝ) + 1))

@[expose] public noncomputable def roundDetBound37 (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) : ℝ :=
  largeFactor35 n *
      roundDetAffine37 K cg c ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) +
    (ctx.Δ : ℝ) ^ 2 * (denseUnit37 K cg c ctx.σ n ctx.Δ : ℝ)

public theorem roundDetAffine37_mono (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    roundDetAffine37 K cg c ctx x y ≤ roundDetAffine37 K cg c ctx x' y' := by
  unfold roundDetAffine37
  gcongr

public theorem roundDetAffine37_scale (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    {H : ℝ} (hH : 1 ≤ H) (x y : ℝ) :
    roundDetAffine37 K cg c ctx (H * x) (H * y) ≤ H * roundDetAffine37 K cg c ctx x y := by
  have e : H * roundDetAffine37 K cg c ctx x y - roundDetAffine37 K cg c ctx (H * x) (H * y) =
      (H - 1) * roundDetAffine37 K cg c ctx 0 0 := by
    unfold roundDetAffine37
    ring
  have h0 : 0 ≤ roundDetAffine37 K cg c ctx 0 0 := by
    unfold roundDetAffine37
    positivity
  have := mul_nonneg (sub_nonneg.mpr hH) h0
  linarith

public theorem detRoundNat37_eq_affine (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    (detRoundNat37 K cg c ctx L : ℝ) = roundDetAffine37 K cg c ctx ((selected35 ctx L).card : ℝ)
      (∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card : ℝ)) +
      ((denseGroups L ctx.Δ).card : ℝ) * (denseUnit37 K cg c ctx.σ n ctx.Δ : ℝ) := by
  unfold detRoundNat37 roundDetAffine37
  rw [BeyondImp033Ledger.ordCost33_eq]
  push_cast
  ring

public theorem detRoundNat37_le (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hΔ : 0 < ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    (detRoundNat37 K cg c ctx L : ℝ) ≤ roundDetBound37 K cg c ctx := by
  have hL := selected35_card_le_real ctx L hΔ hB
  have hS := selected35_ground_sum_le_real ctx L hΔ hB
  have hd : ((denseGroups L ctx.Δ).card : ℝ) ≤ (ctx.Δ : ℝ) ^ 2 := by
    exact_mod_cast (card_denseGroups_lt L hΔ).le
  have hA := (roundDetAffine37_mono K cg c ctx hL hS).trans
    (roundDetAffine37_scale K cg c ctx (one_le_largeFactor35 n) _ _)
  have hD := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (denseUnit37 K cg c ctx.σ n ctx.Δ))
  rw [detRoundNat37_eq_affine, roundDetBound37]
  linarith

@[expose] public noncomputable def ledgerBound37 (K : RoundConsts74) (cg c : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℝ :=
  5 * (ctx.Δ : ℝ) * roundDetBound37 K cg c ctx +
    ((cg * (lg31 n + 1) + round37Coef K cg c n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
    5 * (round37Coef K cg c n : ℝ) * runsBound37 ctx.σ n ctx.Δ

public theorem runsBound37_nonneg (σ n D : ℕ) : 0 ≤ runsBound37 σ n D := by
  have l0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have a0 : 0 ≤ (n : ℝ) * ((D : ℝ) + 1) ^ 7 +
      (n : ℝ) ^ 2 * ((Nat.log 2 (D ^ 2) : ℝ) + 1) / ((D : ℝ) + 1) := by positivity
  have b0 : 0 ≤ (2250 * (BeyondImp036Anchor.anchorConst 81 : ℝ) + 602514) * n *
      ((D : ℝ) + 1) ^ 8 * Real.log ((n : ℝ) + 2) :=
    mul_nonneg (by positivity) l0
  have c0 : 0 ≤ 1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D := by
    have : 0 ≤ 1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) :=
      mul_nonneg (by positivity) l0
    exact div_nonneg this (Nat.cast_nonneg _)
  unfold runsBound37 ordinaryBound36 hRunsBound37
  have d0 : 0 ≤ 600000 * Real.log ((n : ℝ) + 2) := mul_nonneg (by norm_num) l0
  have e0 : 0 ≤ 3 * (n : ℝ) * (5 * D + 1) := by positivity
  have f0 := mul_nonneg d0 a0
  have g0 := add_nonneg b0 c0
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg f0 e0))
    (mul_nonneg (Nat.cast_nonneg _) g0)

public theorem ld37_ledger_le_of_runs (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (hval : L.Valid point Δ')
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦ π s j b u))
    (hruns : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (selected35 ctx L) (fun s b ↦ π s j b u) u else 0) : ℕ) : ℝ)) ≤
      runsBound37 ctx.σ n ctx.Δ)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
      ledgerBound37 K cg c ctx L := by
  refine (ld37_expected_loop_le K cg c ctx L hn hval π ch hch hruns t).trans ?_
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hD : ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      roundDet37 K cg c ctx L j else 0) : ℕ) : ℝ) ≤
      (ctx.activeRounds : ℝ) * (detRoundNat37 K cg c ctx L : ℝ) +
        ((cg * (lg31 n + 1) + round37Coef K cg c n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    have := sum_roundDet37_le_nat K cg c ctx L
    exact_mod_cast this
  have hc := detRoundNat37_le K cg c ctx L (by omega) hB
  have hc0 : (0 : ℝ) ≤ (detRoundNat37 K cg c ctx L : ℝ) := Nat.cast_nonneg _
  have h1 : (ctx.activeRounds : ℝ) * (detRoundNat37 K cg c ctx L : ℝ) ≤
      5 * ctx.Δ * roundDetBound37 K cg c ctx := mul_le_mul hA hc hc0 (by positivity)
  unfold ledgerBound37
  linarith

public theorem ld37_ledger_le (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ)
    (padS : Fin ctx.σ → ℕ → Draws33 ctx → List (Fin n))
    (padD : Fin ctx.σ → ℕ → Fin L.G → Draws33 ctx → List (Fin n))
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦
        pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j b u))
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
      ledgerBound37 K cg c ctx L := by
  set π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n :=
    fun s ↦ pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) with hπ
  have hruns := uavg_activeRuns37_le ctx L hn hΔ hval (fun _ ↦ selected35 ctx L) π
    (fun s j _ u ↦ pi36_hsp ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j u)
    (fun s j _ g h u ↦ pi36_hde ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j g h u)
  exact ld37_ledger_le_of_runs K cg c ctx L hn hΔ hB hval π ch hch hruns t

public theorem ld37_ledger_le_tab (K : RoundConsts74) (cg c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ) (r : ℕ)
    (padS : Fin ctx.σ → ℕ → Draws33 ctx → List (Fin n))
    (padD : Fin ctx.σ → ℕ → Fin L.G → Draws33 ctx → List (Fin n))
    (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx → Fin ctx.rounds → ℕ)
    (hch : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j ≤ round37Charge K cg c ctx L u j (fun s b ↦
        pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j b u)) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ledgerBound37 K cg c ctx L) := by
  show tableExp n r _ _ ≤ _
  refine (tableExp_mono fun t ↦ ENNReal.ofReal_le_ofReal
    (ld37_ledger_le K cg c ctx L hn hΔ hB hval padS padD ch hch t)).trans ?_
  rw [tableExp_const]

end Explicit

section Asymp

open BeyondImp035Asymp BeyondImp036Asymp BeyondImp037Param BeyondImp036Anchor

public theorem as37_param_facts {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ ((1 : ℝ) / 9) ∧ (n : ℝ) ^ ((1 : ℝ) / 9) ≤ p37Delta n ∧
      (p37Delta n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 9) ∧
      (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 9)) ^ 9 ∧
      (n : ℝ) ^ ((17 : ℝ) / 9) = ((n : ℝ) ^ ((1 : ℝ) / 9)) ^ 17 :=
  ⟨p37_one_le_Y hn, p37Delta_ge_Y n, p37Delta_le_two_Y hn, (p37_Y_pow n).symm,
    (p37_Y_pow17 n).symm⟩

public theorem as37_monos {Y D N : ℝ} (hY : 1 ≤ Y) (hD1 : Y ≤ D) (hD2 : D ≤ 2 * Y)
    (hN : N = Y ^ 9) :
    D * (N / D ^ 2) * N ≤ Y ^ 17 ∧ D * (N / D ^ 2) ≤ N ∧ D * (N ^ 2 / D ^ 2) ≤ Y ^ 17 ∧
      D * N ≤ 2 * Y ^ 17 ∧ D ^ 3 * N ≤ 8 * Y ^ 17 ∧ D ≤ 2 * Y ^ 17 ∧ N ≤ Y ^ 17 ∧
      1 ≤ Y ^ 17 ∧ D ^ 5 * N ≤ 32 * Y ^ 17 ∧ N * (D + 1) ^ 7 ≤ 2187 * Y ^ 17 ∧
      N * (D + 1) ^ 8 ≤ 6561 * Y ^ 17 ∧ N ^ 2 ≤ Y ^ 17 * D := by
  have Y0 : 0 < Y := by linarith
  have D0 : 0 < D := by linarith
  have D1 : 1 ≤ D := by linarith
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have mono : ∀ k : ℕ, k ≤ 17 → Y ^ k ≤ Y ^ 17 := fun k hk ↦ pow_le_pow_right₀ hY hk
  have hY1 : Y ≤ Y ^ 17 := by simpa using mono 1 (by norm_num)
  have hDE : D ^ 2 * (N / D ^ 2) = N := by field_simp
  have hDF : D ^ 2 * (N ^ 2 / D ^ 2) = N ^ 2 := by field_simp
  have hN2 : N ^ 2 ≤ Y ^ 17 * D := by
    rw [hN]
    calc (Y ^ 9) ^ 2 = Y ^ 17 * Y := by ring
      _ ≤ Y ^ 17 * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have hDN : D * N ≤ 2 * Y ^ 17 := by
    calc D * N ≤ (2 * Y) * N := mul_le_mul_of_nonneg_right hD2 N0
      _ = 2 * Y ^ 10 := by rw [hN]; ring
      _ ≤ 2 * Y ^ 17 := by linarith [mono 10 (by norm_num)]
  have hD13 : D + 1 ≤ 3 * Y := by linarith
  refine ⟨?_, ?_, ?_, hDN, ?_, by linarith, by rw [hN]; exact mono 9 (by norm_num),
    one_le_pow₀ hY, ?_, ?_, ?_, hN2⟩
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N / D ^ 2) * N * D = (D ^ 2 * (N / D ^ 2)) * N := by ring
      _ = N ^ 2 := by rw [hDE]; ring
      _ ≤ Y ^ 17 * D := hN2
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N / D ^ 2) * D = D ^ 2 * (N / D ^ 2) := by ring
      _ = N := hDE
      _ ≤ N * D := le_mul_of_one_le_right N0 D1
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N ^ 2 / D ^ 2) * D = D ^ 2 * (N ^ 2 / D ^ 2) := by ring
      _ = N ^ 2 := hDF
      _ ≤ Y ^ 17 * D := hN2
  · calc D ^ 3 * N ≤ (2 * Y) ^ 3 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0.le hD2 3) N0
      _ = 8 * Y ^ 12 := by rw [hN]; ring
      _ ≤ 8 * Y ^ 17 := by linarith [mono 12 (by norm_num)]
  · calc D ^ 5 * N ≤ (2 * Y) ^ 5 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0.le hD2 5) N0
      _ = 32 * Y ^ 14 := by rw [hN]; ring
      _ ≤ 32 * Y ^ 17 := by linarith [mono 14 (by norm_num)]
  · calc N * (D + 1) ^ 7 ≤ N * (3 * Y) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hD13 7) N0
      _ = 2187 * Y ^ 16 := by rw [hN]; ring
      _ ≤ 2187 * Y ^ 17 := by linarith [mono 16 (by norm_num)]
  · calc N * (D + 1) ^ 8 ≤ N * (3 * Y) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hD13 8) N0
      _ = 6561 * Y ^ 17 := by rw [hN]; ring

public theorem as37_Q {P Λ : ℝ} (hP : 1 ≤ P) (hΛ : 1 ≤ Λ) (c : ℕ) :
    1 ≤ P * Λ ^ (c + 1) ∧ Λ ≤ P * Λ ^ (c + 1) ∧ P * Λ ≤ P * Λ ^ (c + 1) ∧
      Λ ^ c ≤ P * Λ ^ (c + 1) := by
  have l1 : Λ ≤ Λ ^ (c + 1) := le_self_pow₀ hΛ (by omega)
  have l2 : Λ ^ c ≤ Λ ^ (c + 1) := pow_le_pow_right₀ hΛ (by omega)
  have L0 : 0 ≤ Λ ^ (c + 1) := by positivity
  have p1 : Λ ^ (c + 1) ≤ P * Λ ^ (c + 1) := le_mul_of_one_le_left L0 hP
  refine ⟨by linarith, by linarith, mul_le_mul_of_nonneg_left l1 (by linarith), by linarith⟩

public theorem as37_kappa_le (cg c : ℕ) {n : ℕ} (hn : 1 ≤ n) {ε' : ℝ} (hε' : 0 ≤ ε') :
    (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ c ≤
      (cg : ℝ) * 6 ^ c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  obtain ⟨-, -, -, q4⟩ := as37_Q hP Λ1 c
  have h1 : ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ c ≤ (6 * (Real.log n + 1)) ^ c :=
    pow_le_pow_left₀ (by positivity) hl c
  have h2 : (6 * (Real.log n + 1)) ^ c ≤ 6 ^ c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left q4 (by positivity)
  calc (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ c ≤
        (cg : ℝ) * (6 ^ c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
    _ = _ := by ring

@[expose] public noncomputable def as37CoefC (C C1 : ℝ) (cU cg c : ℕ) : ℝ :=
  (cg : ℝ) * 6 ^ c + as31CoefC C C1 cU cg

public theorem as37CoefC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg c : ℕ) :
    0 ≤ as37CoefC C C1 cU cg c := by
  unfold as37CoefC as31CoefC; positivity

public theorem as37_coef_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (cU cg c : ℕ) {n : ℕ} (hn : 1 ≤ n) (hε' : 0 ≤ ε') :
    (round37Coef (queryConsts74 T C C1 ε' n cU) cg c n : ℝ) ≤
      as37CoefC C C1 cU cg c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) := by
  set K := queryConsts74 T C C1 ε' n cU
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  obtain ⟨-, -, q3, -⟩ := as37_Q hP Λ1 c
  have hκ := as37_kappa_le cg c hn hε'
  have hco := as35_coef_le T hC hC1 cU cg hn hε'
  have e : (round37Coef K cg c n : ℝ) =
      (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ c + ((K.Qg + K.Ag + K.cU : ℕ) : ℝ) := by
    simp only [round37Coef, lg31]
    push_cast
    ring
  have hG : ((K.Qg + K.Ag + K.cU : ℕ) : ℝ) ≤ (round33Coef K cg n : ℝ) := by
    unfold round33Coef
    exact_mod_cast Nat.le_add_left _ _
  have Kc0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  have h3 : as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1)) ≤
      as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) :=
    mul_le_mul_of_nonneg_left q3 Kc0
  rw [e]
  unfold as37CoefC
  have e2 : ((cg : ℝ) * 6 ^ c + as31CoefC C C1 cU cg) *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) =
      (cg : ℝ) * 6 ^ c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) +
        as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) := by ring
  rw [e2]
  linarith

@[expose] public noncomputable def as37DetC (C C1 : ℝ) (cB cU cg c : ℕ) : ℝ :=
  6660 * cg + 2480 * cg * 6 ^ c + 360 * as35GeoC C C1 cU + 1240 * as37CoefC C C1 cU cg c +
    4360 * (4 * (6 * cB + 1) + 1390) + 1090 * (180 + cg) + 390 * cg

public theorem as37DetC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg c : ℕ) :
    0 ≤ as37DetC C C1 cB cU cg c := by
  have := as37CoefC_nonneg hC hC1 cU cg c
  unfold as37DetC as35GeoC; positivity

public theorem as37_det_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p37Delta n) :
    5 * (ctx.Δ : ℝ) * roundDetAffine37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx
        ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) ≤
      as37DetC C C1 cB cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  have hT := as31_T_le cB hn
  have hgeo := as35_geo_le (bfsSteps74 cB) hC hC1 cU hn hε'
  have hco := as37_coef_le (bfsSteps74 cB) hC hC1 cU cg c hn hε'
  have hκ := as37_kappa_le cg c hn hε'
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as37_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨m_DEN, m_DE, m_DF, m_DN, m_D3N, m_D, m_N, Y17, -, -, -, -⟩ :=
    as37_monos hY1 hYD hDY hN
  obtain ⟨q1, q2, q3, -⟩ := as37_Q hP Λ1 c
  have hTK : ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T n : ℝ) =
      (bfsSteps74 cB n : ℝ) := rfl
  have H0 : 0 ≤ as35GeoC C C1 cU := by unfold as35GeoC; positivity
  have Kc0 := as37CoefC_nonneg hC hC1 cU cg c
  unfold roundDetAffine37
  rw [hσ, as36_baseCount, hTK, hW]
  try simp only [lg31]
  push_cast
  set Qg := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).Qg : ℝ)
  set Kg := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).Kg : ℝ)
  set c5 := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).c5 : ℝ)
  set cUK := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).cU : ℝ)
  set Co := (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ)
  set T := (bfsSteps74 cB n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (ctx.Δ : ℝ)
  set E := (n : ℝ) / D ^ 2 with hEdef
  set F := (n : ℝ) ^ 2 / D ^ 2 with hFdef
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as37CoefC C C1 cU cg c
  set H := as35GeoC C C1 cU
  set Q := P * Λ ^ (c + 1)
  have D0 : 0 < D := by linarith
  have D1 : 1 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have N1 : 1 ≤ N := x1
  have E0 : 0 ≤ E := div_nonneg N0 (sq_nonneg D)
  have F0 : 0 ≤ F := div_nonneg (sq_nonneg N) (sq_nonneg D)
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have Q0 : 0 ≤ Q := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have cB0 : (0 : ℝ) ≤ cB := Nat.cast_nonneg _
  have Qg0 : 0 ≤ Qg := Nat.cast_nonneg _
  have Kg0 : 0 ≤ Kg := Nat.cast_nonneg _
  have c50 : 0 ≤ c5 := Nat.cast_nonneg _
  have cU0 : 0 ≤ cUK := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y ^ 17 := by linarith
  have six0 : (0 : ℝ) ≤ 6 ^ c := by positivity
  have QY : Y ^ 17 ≤ Q * Y ^ 17 := le_mul_of_one_le_left Y0 q1
  have ΛY : Λ * Y ^ 17 ≤ Q * Y ^ 17 := mul_le_mul_of_nonneg_right q2 Y0
  have a1 : 185 * cgR * (ℓ + 1) * (D * E * N + D * N + D * E + D) ≤
      6660 * cgR * (Q * Y ^ 17) := by
    have hB : D * E * N + D * N + D * E + D ≤ 6 * Y ^ 17 := by
      linarith only [m_DEN, m_DN, m_DE, m_D, m_N]
    have hB0 : 0 ≤ D * E * N + D * N + D * E + D := by positivity
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 185 * cgR))
      hB hB0 (by positivity)
    have h2 : 185 * cgR * (6 * Λ) * (6 * Y ^ 17) = 6660 * cgR * (Λ * Y ^ 17) := by ring
    have h3 := mul_le_mul_of_nonneg_left ΛY (by positivity : (0 : ℝ) ≤ 6660 * cgR)
    linarith only [h, h2, h3]
  have a2 : 1240 * (cgR * (ℓ + 1) ^ c) * (D * E * N + D * E) ≤
      2480 * cgR * 6 ^ c * (Q * Y ^ 17) := by
    have hB : D * E * N + D * E ≤ 2 * Y ^ 17 := by linarith only [m_DEN, m_DE, m_N]
    have h := mul_le_mul hκ hB (by positivity) (by positivity)
    have e : cgR * 6 ^ c * Q * (2 * Y ^ 17) = 2 * cgR * 6 ^ c * (Q * Y ^ 17) := by ring
    nlinarith only [h, e]
  have a3 : 180 * (D * N * (25 * Qg + 7000 + cUK + Kg) + D * E * c5) ≤
      360 * H * (Q * Y ^ 17) := by
    have hDE2 : D * E ≤ D * N := m_DE.trans (le_mul_of_one_le_left N0 D1)
    have s1 : D * E * c5 ≤ D * N * c5 := mul_le_mul_of_nonneg_right hDE2 c50
    have hg' : 25 * Qg + 7000 + cUK + Kg + c5 ≤ H * Q :=
      hgeo.trans (mul_le_mul_of_nonneg_left q3 H0)
    have s2 : D * N * (25 * Qg + 7000 + cUK + Kg + c5) ≤ (2 * Y ^ 17) * (H * Q) :=
      mul_le_mul m_DN hg' (by positivity) (by positivity)
    have e : (2 * Y ^ 17) * (H * Q) = 2 * H * (Q * Y ^ 17) := by ring
    linarith only [s1, s2, e]
  have a4 : 1240 * Co * (D * F) ≤ 1240 * Kc * (Q * Y ^ 17) := by
    have := mul_le_mul hco m_DF (by positivity) (Co0.trans hco)
    have e : Kc * Q * Y ^ 17 = Kc * (Q * Y ^ 17) := by ring
    linarith only [this, e]
  have a5 : 545 * (D ^ 3 * (2 * T + 671 * N + 719)) ≤
      4360 * (4 * (6 * cB + 1) + 1390) * (Q * Y ^ 17) := by
    have hNΛ : N ≤ N * Λ := le_mul_of_one_le_right N0 Λ1
    have hin : 2 * T + 671 * N + 719 ≤ (4 * (6 * cB + 1) + 1390) * (N * Λ) := by
      have : T ≤ 2 * (6 * cB + 1) * N * Λ := by linarith only [hT, N0]
      linarith only [this, hNΛ, N1]
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ D ^ 3)
    have e : D ^ 3 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) =
        (4 * (6 * cB + 1) + 1390) * Λ * (D ^ 3 * N) := by ring
    have h2 := mul_le_mul_of_nonneg_left m_D3N
      (by positivity : (0 : ℝ) ≤ (4 * (6 * cB + 1) + 1390) * Λ)
    have h3 := mul_le_mul_of_nonneg_left ΛY
      (by positivity : (0 : ℝ) ≤ 8 * (4 * (6 * cB + 1) + 1390))
    nlinarith only [h1, e, h2, h3]
  have a6 : 545 * (D * (90 * N + 90 + cgR)) ≤ 1090 * (180 + cgR) * (Q * Y ^ 17) := by
    have hin : 90 * N + 90 + cgR ≤ (180 + cgR) * N := by
      have := mul_le_mul_of_nonneg_left N1 cg0
      linarith only [this, N1]
    have h1 := mul_le_mul_of_nonneg_left hin D0.le
    have e : D * ((180 + cgR) * N) = (180 + cgR) * (D * N) := by ring
    have h2 := mul_le_mul_of_nonneg_left m_DN (by positivity : (0 : ℝ) ≤ 180 + cgR)
    have h3 := mul_le_mul_of_nonneg_left QY (by positivity : (0 : ℝ) ≤ 2 * (180 + cgR))
    nlinarith only [h1, e, h2, h3]
  have a7 : 5 * cgR * (D * N + 38 * D) ≤ 390 * cgR * (Q * Y ^ 17) := by
    have : D * N + 38 * D ≤ 78 * Y ^ 17 := by linarith only [m_DN, m_D]
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 5 * cgR)
    have h3 := mul_le_mul_of_nonneg_left QY (by positivity : (0 : ℝ) ≤ 390 * cgR)
    nlinarith only [h, h3]
  have hfin : as37DetC C C1 cB cU cg c * (P * Λ ^ (c + 1) * Y ^ 17) =
      6660 * cgR * (Q * Y ^ 17) + 2480 * cgR * 6 ^ c * (Q * Y ^ 17) + 360 * H * (Q * Y ^ 17) +
        1240 * Kc * (Q * Y ^ 17) + 4360 * (4 * (6 * cB + 1) + 1390) * (Q * Y ^ 17) +
        1090 * (180 + cgR) * (Q * Y ^ 17) + 390 * cgR * (Q * Y ^ 17) := by
    unfold as37DetC; ring
  rw [hfin]
  calc _ = 185 * cgR * (ℓ + 1) * (D * E * N + D * N + D * E + D) +
        1240 * (cgR * (ℓ + 1) ^ c) * (D * E * N + D * E) +
        180 * (D * N * (25 * Qg + 7000 + cUK + Kg) + D * E * c5) + 1240 * Co * (D * F) +
        545 * (D ^ 3 * (2 * T + 671 * N + 719)) + 545 * (D * (90 * N + 90 + cgR)) +
        5 * cgR * (D * N + 38 * D) := by
        ring
    _ ≤ _ := by
        linarith only [a1, a2, a3, a4, a5, a6, a7]

@[expose] public noncomputable def as37DenseC (C C1 : ℝ) (cB cU cg c : ℕ) : ℝ :=
  8640 * cg * 6 ^ c + 4320 * as37CoefC C C1 cU cg c + 5760 * (4 * (6 * cB + 1) + 1390) +
    259200 + 8640 * cg

public theorem as37DenseC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg c : ℕ) :
    0 ≤ as37DenseC C C1 cB cU cg c := by
  have := as37CoefC_nonneg hC hC1 cU cg c
  unfold as37DenseC; positivity

public theorem as37_dense_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p37Delta n) :
    5 * (Δ : ℝ) * ((Δ : ℝ) ^ 2 *
        (denseUnit37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c 36 n Δ : ℝ)) ≤
      as37DenseC C C1 cB cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hT := as31_T_le cB hn
  have hco := as37_coef_le (bfsSteps74 cB) hC hC1 cU cg c hn hε'
  have hκ := as37_kappa_le cg c hn hε'
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as37_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, -, m_D3N, -, -, Y17, m_D5N, -, -, -⟩ := as37_monos hY1 hYD hDY hN
  obtain ⟨q1, q2, -, -⟩ := as37_Q hP Λ1 c
  have hTK : ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T n : ℝ) =
      (bfsSteps74 cB n : ℝ) := rfl
  have Kc0 := as37CoefC_nonneg hC hC1 cU cg c
  unfold denseUnit37 denseOrdUnit36
  rw [BeyondImp033Ledger.ordCost33_eq]
  push_cast
  rw [hTK, hW]
  try simp only [lg31]
  set Co := (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ)
  set T := (bfsSteps74 cB n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (Δ : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as37CoefC C C1 cU cg c
  set Q := P * Λ ^ (c + 1)
  have D0 : 0 < D := by linarith
  have N0 : 0 ≤ N := by linarith
  have N1 : 1 ≤ N := x1
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have Q0 : 0 ≤ Q := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have cB0 : (0 : ℝ) ≤ cB := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y ^ 17 := by linarith
  have QY : Y ^ 17 ≤ Q * Y ^ 17 := le_mul_of_one_le_left Y0 q1
  have ΛY : Λ * Y ^ 17 ≤ Q * Y ^ 17 := mul_le_mul_of_nonneg_right q2 Y0
  have D3 : D ^ 3 ≤ D ^ 3 * N := le_mul_of_one_le_right (by positivity) N1
  have D5 : D ^ 5 ≤ D ^ 5 * N := le_mul_of_one_le_right (by positivity) N1
  have D3N1 : D ^ 3 * (N + 1) ≤ 16 * Y ^ 17 := by nlinarith only [D3, m_D3N]
  have e1 : 540 * (cgR * (ℓ + 1) ^ c) * (D ^ 3 * (N + 1)) ≤
      8640 * cgR * 6 ^ c * (Q * Y ^ 17) := by
    have h := mul_le_mul hκ D3N1 (by positivity) (by positivity)
    have e : cgR * 6 ^ c * Q * (16 * Y ^ 17) = 16 * cgR * 6 ^ c * (Q * Y ^ 17) := by ring
    nlinarith only [h, e]
  have e2 : 540 * Co * (D ^ 3 * N) ≤ 4320 * Kc * (Q * Y ^ 17) := by
    have := mul_le_mul hco m_D3N (by positivity) (Co0.trans hco)
    have e : Kc * Q * (8 * Y ^ 17) = 8 * Kc * (Q * Y ^ 17) := by ring
    linarith only [this, e]
  have e3 : 180 * (D ^ 5 * (2 * T + 671 * N + 719)) ≤
      5760 * (4 * (6 * cB + 1) + 1390) * (Q * Y ^ 17) := by
    have hNΛ : N ≤ N * Λ := le_mul_of_one_le_right N0 Λ1
    have hin : 2 * T + 671 * N + 719 ≤ (4 * (6 * cB + 1) + 1390) * (N * Λ) := by
      have : T ≤ 2 * (6 * cB + 1) * N * Λ := by linarith only [hT, N0]
      linarith only [this, hNΛ, N1]
    have h1 := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ D ^ 5)
    have e : D ^ 5 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) =
        (4 * (6 * cB + 1) + 1390) * Λ * (D ^ 5 * N) := by ring
    have h2 := mul_le_mul_of_nonneg_left m_D5N
      (by positivity : (0 : ℝ) ≤ (4 * (6 * cB + 1) + 1390) * Λ)
    have h3 := mul_le_mul_of_nonneg_left ΛY
      (by positivity : (0 : ℝ) ≤ 32 * (4 * (6 * cB + 1) + 1390))
    nlinarith only [h1, e, h2, h3]
  have e4 : 180 * (D ^ 3 * (90 * N + 90)) ≤ 259200 * (Q * Y ^ 17) := by
    have : D ^ 3 * (90 * N + 90) ≤ 180 * (D ^ 3 * N) := by nlinarith only [D3]
    linarith only [this, m_D3N, QY]
  have e5 : 180 * cgR * (D ^ 5 + D ^ 3 * N + D ^ 3) ≤ 8640 * cgR * (Q * Y ^ 17) := by
    have : D ^ 5 + D ^ 3 * N + D ^ 3 ≤ 48 * Y ^ 17 := by
      linarith only [D3, D5, m_D3N, m_D5N]
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 180 * cgR)
    have h3 := mul_le_mul_of_nonneg_left QY (by positivity : (0 : ℝ) ≤ 8640 * cgR)
    nlinarith only [h, h3]
  have hfin : as37DenseC C C1 cB cU cg c * (P * Λ ^ (c + 1) * Y ^ 17) =
      8640 * cgR * 6 ^ c * (Q * Y ^ 17) + 4320 * Kc * (Q * Y ^ 17) +
        5760 * (4 * (6 * cB + 1) + 1390) * (Q * Y ^ 17) + 259200 * (Q * Y ^ 17) +
        8640 * cgR * (Q * Y ^ 17) := by
    unfold as37DenseC; ring
  rw [hfin]
  calc _ = 540 * (cgR * (ℓ + 1) ^ c) * (D ^ 3 * (N + 1)) + 540 * Co * (D ^ 3 * N) +
        180 * (D ^ 5 * (2 * T + 671 * N + 719)) + 180 * (D ^ 3 * (90 * N + 90)) +
        180 * cgR * (D ^ 5 + D ^ 3 * N + D ^ 3) := by ring
    _ ≤ _ := by linarith only [e1, e2, e3, e4, e5]

@[expose] public noncomputable def as37BdC (C C1 : ℝ) (cU cg c : ℕ) : ℝ :=
  120 * (6 * cg + as37CoefC C C1 cU cg c)

public theorem as37BdC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg c : ℕ) :
    0 ≤ as37BdC C C1 cU cg c := by
  have := as37CoefC_nonneg hC hC1 cU cg c
  unfold as37BdC; positivity

public theorem as37_bd_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : ctx.Δ = p37Delta n) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((cg * (lg31 n + 1) + round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℕ) :
        ℝ) * ((n : ℝ) * L.bd.card) ≤
      as37BdC C C1 cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  have hℓ := p31_clog_le hn
  have hco := as37_coef_le (bfsSteps74 cB) hC hC1 cU cg c hn hε'
  obtain ⟨hY1, hYD, -, hN, hW⟩ := as37_param_facts hn
  obtain ⟨-, q2, -, -⟩ := as37_Q hP Λ1 c
  have Kc0 := as37CoefC_nonneg hC hC1 cU cg c
  have hb : (L.bd.card : ℝ) * p37Delta n ≤ 24 * n * (Nat.clog 2 (n + 2) : ℝ) := by
    have : L.bd.card * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) :=
      (Nat.mul_le_mul_right _ (p31_bd_card_le L)).trans (hΔ ▸ hB)
    exact_mod_cast this
  rw [hW]
  have ecast : ((cg * (lg31 n + 1) +
      round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℕ) : ℝ) =
      (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) +
        (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ) := by
    push_cast; rfl
  rw [ecast]
  set Co := (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (p37Delta n : ℝ)
  set b := (L.bd.card : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as37CoefC C C1 cU cg c
  set Q := P * Λ ^ (c + 1)
  have Y0 : 0 < Y := by linarith
  have N0 : 0 ≤ N := by linarith
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have Y17 : 0 ≤ Y ^ 17 := by positivity
  have hNb : N * b ≤ 120 * Λ * Y ^ 17 := by
    have step : N * b * Y ≤ (24 * Y ^ 17 * ℓ) * Y := by
      have h1 : N * b * Y ≤ N * (b * D) := by
        have := mul_le_mul_of_nonneg_left hYD (mul_nonneg N0 b0)
        linarith only [this]
      have h2 : N * (b * D) ≤ N * (24 * N * ℓ) := mul_le_mul_of_nonneg_left hb N0
      have h3 : N * (24 * N * ℓ) = (24 * Y ^ 17 * ℓ) * Y := by rw [hN]; ring
      linarith only [h1, h2, h3]
    have s := le_of_mul_le_mul_right step Y0
    have : 24 * Y ^ 17 * ℓ ≤ 24 * Y ^ 17 * (5 * Λ) :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    linarith only [s, this]
  have hcoef : cgR * (ℓ + 1) + Co ≤ (6 * cgR + Kc) * Q := by
    have h1 : cgR * (ℓ + 1) ≤ cgR * (6 * Λ) := mul_le_mul_of_nonneg_left hl cg0
    have h3 : cgR * Λ ≤ cgR * Q := mul_le_mul_of_nonneg_left q2 cg0
    linarith only [h1, h3, hco]
  have hmain := mul_le_mul hcoef hNb (mul_nonneg N0 b0)
    (mul_nonneg (by positivity) (by positivity : (0 : ℝ) ≤ Q))
  have e : (6 * cgR + Kc) * Q * (120 * Λ * Y ^ 17) =
      as37BdC C C1 cU cg c * (P * Λ ^ (c + 2) * Y ^ 17) := by
    unfold as37BdC; simp only [Q]; ring
  linarith only [hmain, e]

@[expose] public noncomputable def as37RunK : ℝ :=
  191931600000 + 2409 + 472392 * (2250 * (anchorConst 81 : ℝ) + 602514) + 76032

public theorem as37RunK_nonneg : 0 ≤ as37RunK := by
  unfold as37RunK; positivity

public theorem as37_runsBound_le {n : ℕ} (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p37Delta n) :
    runsBound37 36 n Δ ≤ as37RunK * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hL2 := as35_natLog_le hn (hΔ ▸ p37Delta_le_self n : Δ ≤ n)
  have hlog2 := as35_log_two_le hn
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as37_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, m_DN, -, -, m_N, Y17, -, m_N7, m_N8, m_N2⟩ := as37_monos hY1 hYD hDY hN
  have Ca0 : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  unfold runsBound37 ordinaryBound36 hRunsBound37 as37RunK
  rw [hW]
  push_cast
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (Δ : ℝ)
  set L2 := (Nat.log 2 (Δ ^ 2) : ℝ)
  set lg := Real.log ((n : ℝ) + 2)
  set N := (n : ℝ)
  set Ca := (anchorConst 81 : ℝ)
  have Y0 : 0 < Y := by linarith
  have D0 : 0 < D := by linarith
  have N0 : 0 ≤ N := by linarith
  have Λ0 : 0 ≤ Λ := by linarith
  have L20 : 0 ≤ L2 := Nat.cast_nonneg _
  have Y17' : 0 ≤ Y ^ 17 := by positivity
  have hΛY : Y ^ 17 ≤ Λ * Y ^ 17 := le_mul_of_one_le_left Y17' Λ1
  have hΛ2Y : Λ * Y ^ 17 ≤ Λ ^ 2 * Y ^ 17 := by
    have : Λ ≤ Λ ^ 2 := by nlinarith only [Λ1]
    exact mul_le_mul_of_nonneg_right this Y17'
  have s2 : N ^ 2 * (L2 + 1) / (D + 1) ≤ 4 * Λ * Y ^ 17 := by
    rw [div_le_iff₀ (by linarith only [D0])]
    have hN2 : N ^ 2 ≤ Y ^ 17 * (D + 1) :=
      m_N2.trans (mul_le_mul_of_nonneg_left (by linarith only) Y17')
    have := mul_le_mul hN2 hL2 (by positivity) (by positivity)
    linarith only [this]
  have hS0 : 0 ≤ N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1) := by positivity
  have hA1 : lg * (N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1)) ≤ 4382 * (Λ ^ 2 * Y ^ 17) := by
    have hS : N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1) ≤ 2191 * (Λ * Y ^ 17) := by
      linarith only [m_N7, s2, hΛY]
    have := mul_le_mul hlog2 hS hS0 (by positivity)
    have e : 2 * Λ * (2191 * (Λ * Y ^ 17)) = 4382 * (Λ ^ 2 * Y ^ 17) := by ring
    linarith only [this, e]
  have hA4 : N * (D + 1) ^ 8 * lg ≤ 13122 * (Λ ^ 2 * Y ^ 17) := by
    have h := mul_le_mul m_N8 hlog2 hlog0 (by positivity)
    have e : 6561 * Y ^ 17 * (2 * Λ) = 13122 * (Λ * Y ^ 17) := by ring
    linarith only [h, e, hΛ2Y]
  have hA5 : N ^ 2 * lg / D ≤ 2 * (Λ ^ 2 * Y ^ 17) := by
    rw [div_le_iff₀ D0]
    have h1 : N ^ 2 * lg ≤ Y ^ 17 * D * (2 * Λ) :=
      mul_le_mul m_N2 hlog2 hlog0 (by positivity)
    have h2 : Y ^ 17 * D * (2 * Λ) ≤ 2 * (Λ ^ 2 * Y ^ 17) * D := by
      have := mul_le_mul_of_nonneg_left hΛ2Y (by positivity : (0 : ℝ) ≤ 2 * D)
      nlinarith only [this]
    linarith only [h1, h2]
  have hNY : N ≤ Λ ^ 2 * Y ^ 17 := by linarith only [m_N, hΛY, hΛ2Y]
  have hDNY : N * D ≤ 2 * (Λ ^ 2 * Y ^ 17) := by
    have : N * D = D * N := by ring
    linarith only [m_DN, hΛY, hΛ2Y, this]
  have hA4' := mul_le_mul_of_nonneg_left hA4
    (by positivity : (0 : ℝ) ≤ 36 * (2250 * Ca + 602514))
  calc _ = 43800000 * (lg * (N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1))) +
        1095 * (N * D) + 219 * N + 36 * (2250 * Ca + 602514) * (N * (D + 1) ^ 8 * lg) +
        38016 * (N ^ 2 * lg / D) := by ring
    _ ≤ (191931600000 + 2409 + 472392 * (2250 * Ca + 602514) + 76032) * (Λ ^ 2 * Y ^ 17) := by
        have hpos : 0 ≤ Λ ^ 2 * Y ^ 17 := by positivity
        nlinarith only [hA1, hA5, hNY, hDNY, hA4', hpos]

@[expose] public noncomputable def as37RunC (C C1 : ℝ) (cU cg c : ℕ) : ℝ :=
  5 * as37CoefC C C1 cU cg c * as37RunK

public theorem as37RunC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg c : ℕ) :
    0 ≤ as37RunC C C1 cU cg c := by
  have := as37RunK_nonneg
  have := as37CoefC_nonneg hC hC1 cU cg c
  unfold as37RunC; positivity

public theorem as37_runs_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p37Delta n) :
    5 * (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ) *
        runsBound37 36 n Δ ≤
      as37RunC C C1 cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have hco := as37_coef_le (bfsSteps74 cB) hC hC1 cU cg c hn hε'
  have hR := as37_runsBound_le hn hΔ
  have hR0 := runsBound37_nonneg 36 n Δ
  have Co0 : (0 : ℝ) ≤ (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ) :=
    Nat.cast_nonneg _
  have hm := mul_le_mul hco hR hR0 (Co0.trans hco)
  have e : as37RunC C C1 cU cg c *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) =
      5 * (as37CoefC C C1 cU cg c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1)) *
        (as37RunK * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((17 : ℝ) / 9)))) := by
    unfold as37RunC; ring
  rw [e]
  linarith only [hm]

public theorem as37_Λ_mono {n : ℕ} (hn : 1 ≤ n) (ε' : ℝ) {a b : ℕ} (hab : a ≤ b) {k : ℝ}
    (hk : 0 ≤ k) :
    k * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ a * (n : ℝ) ^ ((17 : ℝ) / 9)) ≤
      k * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ b * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have l : (Real.log n + 1) ^ a ≤ (Real.log n + 1) ^ b := pow_le_pow_right₀ Λ1 hab
  have P0 : 0 ≤ (n : ℝ) ^ ε' := by positivity
  have W0 : 0 ≤ (n : ℝ) ^ ((17 : ℝ) / 9) := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l P0) W0) hk

public theorem as37_detH_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p37Delta n) :
    5 * (ctx.Δ : ℝ) * roundDetBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx ≤
      (121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c) *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have h1 := as37_det_le cB cU cg c hC hC1 hε' hn ctx hσ hΔ
  have h2 := as37_dense_le cB cU cg c hC hC1 hε' hn (C := C) (C1 := C1) hΔ
  have l2 := as37_Λ_mono hn ε' (by omega : c + 1 ≤ c + 2) (as37DenseC_nonneg hC hC1 cB cU cg c)
  have hH := as35_largeFactor_le hn
  have H1 := one_le_largeFactor35 n
  have hK := as37DetC_nonneg hC hC1 cB cU cg c
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ0 : 0 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have A0 : 0 ≤ as37DetC C C1 cB cU cg c *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by positivity
  unfold roundDetBound37
  rw [hσ]
  set H := largeFactor35 n
  set X := 5 * (ctx.Δ : ℝ) * roundDetAffine37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c
    ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2)
  set A := as37DetC C C1 cB cU cg c *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 1) * (n : ℝ) ^ ((17 : ℝ) / 9))
  have s1 : H * X ≤ H * A := mul_le_mul_of_nonneg_left h1 (by linarith)
  have s2 : H * A ≤ (121 * (Real.log n + 1)) * A := mul_le_mul_of_nonneg_right hH A0
  have e2 : (121 * (Real.log n + 1)) * A = 121 * as37DetC C C1 cB cU cg c *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
    simp only [A]; ring
  have e1 : 5 * (ctx.Δ : ℝ) * (H * roundDetAffine37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU)
      cg c ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) +
      (ctx.Δ : ℝ) ^ 2 * (denseUnit37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c 36 n
        ctx.Δ : ℝ)) = H * X + 5 * (ctx.Δ : ℝ) * ((ctx.Δ : ℝ) ^ 2 *
          (denseUnit37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c 36 n ctx.Δ : ℝ)) := by
    simp only [X]; ring
  rw [e1]
  have e3 : (121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c) *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) =
      121 * as37DetC C C1 cB cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) +
      as37DenseC C C1 cB cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 2) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by ring
  rw [e3]
  linarith only [s1, s2, e2, h2, l2]

@[expose] public noncomputable def as37LedgerC (C C1 : ℝ) (cB cU cg c : ℕ) : ℝ :=
  121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c + as37BdC C C1 cU cg c +
    as37RunC C C1 cU cg c

public theorem as37LedgerC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg c : ℕ) :
    0 ≤ as37LedgerC C C1 cB cU cg c := by
  have := as37DetC_nonneg hC hC1 cB cU cg c
  have := as37DenseC_nonneg hC hC1 cB cU cg c
  have := as37BdC_nonneg hC hC1 cU cg c
  have := as37RunC_nonneg hC hC1 cU cg c
  unfold as37LedgerC; linarith

public theorem as37_ledger_le (cB cU cg c : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') {n : ℕ} (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hσ : ctx.σ = 36) (hΔ : ctx.Δ = p37Delta n)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ledgerBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L ≤
      as37LedgerC C C1 cB cU cg c *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by
  have h1 := as37_detH_le cB cU cg c hC hC1 hε' hn ctx hσ hΔ
  have h3 := as37_bd_le cB cU cg c hC hC1 hε' hn ctx L hΔ hB
  have h4 := as37_runs_le cB cU cg c hC hC1 hε' hn hΔ
  have k0 : (0 : ℝ) ≤ 121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c := by
    have := as37DetC_nonneg hC hC1 cB cU cg c
    have := as37DenseC_nonneg hC hC1 cB cU cg c
    positivity
  have l1 := as37_Λ_mono hn ε' (by omega : c + 2 ≤ c + 3) k0
  have l3 := as37_Λ_mono hn ε' (by omega : c + 2 ≤ c + 3) (as37BdC_nonneg hC hC1 cU cg c)
  have e : ledgerBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L =
      5 * (ctx.Δ : ℝ) * roundDetBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx +
        ((cg * (lg31 n + 1) + round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n :
          ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
        5 * (round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n : ℝ) *
          runsBound37 ctx.σ n ctx.Δ := by
    unfold ledgerBound37; ring
  rw [e, hσ]
  unfold as37LedgerC
  have e2 : (121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c +
      as37BdC C C1 cU cg c + as37RunC C C1 cU cg c) *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) =
      (121 * as37DetC C C1 cB cU cg c + as37DenseC C C1 cB cU cg c) *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) +
        as37BdC C C1 cU cg c *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) +
        as37RunC C C1 cU cg c *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ (c + 3) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by ring
  rw [e2]
  linarith only [h1, h3, h4, l1, l3]

public theorem as37_absorb {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ CΛ : ℝ, 0 < CΛ ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 →
      (n : ℝ) ^ ε' * (Real.log n + 1) ^ k * (n : ℝ) ^ ((17 : ℝ) / 9) ≤
          CΛ * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C0, hC0, h0⟩ := p31_log_pow_le (by positivity : 0 < ε / 4) k
  refine ⟨C0, hC0, fun n hn ε' hε'0 hε'1 ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x0 : (0 : ℝ) < n := by linarith
  have Λ0 : 0 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hP : (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le x1 hε'1
  have hL := h0 n hn
  have e1 : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((17 : ℝ) / 9) =
      (n : ℝ) ^ ((17 : ℝ) / 9 + ε / 2) := by
    rw [← Real.rpow_add x0, ← Real.rpow_add x0]; congr 1; ring
  have m1 : (n : ℝ) ^ ((17 : ℝ) / 9 + ε / 2) ≤ (n : ℝ) ^ ((17 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have L3 : 0 ≤ (Real.log n + 1) ^ k := pow_nonneg Λ0 k
  have W0 : 0 ≤ (n : ℝ) ^ ((17 : ℝ) / 9) := by positivity
  calc (n : ℝ) ^ ε' * (Real.log n + 1) ^ k * (n : ℝ) ^ ((17 : ℝ) / 9)
      ≤ (n : ℝ) ^ (ε / 4) * (C0 * (n : ℝ) ^ (ε / 4)) * (n : ℝ) ^ ((17 : ℝ) / 9) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hP hL L3 (by positivity)) W0
    _ = C0 * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((17 : ℝ) / 9)) := by ring
    _ = C0 * (n : ℝ) ^ ((17 : ℝ) / 9 + ε / 2) := by rw [e1]
    _ ≤ C0 * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := mul_le_mul_of_nonneg_left m1 hC0.le

public theorem as37_ledger_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cg c : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p37Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ledgerBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L ≤
        Cl * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨CΛ, hCΛ, habs⟩ := as37_absorb hε (c + 3)
  have hK := as37LedgerC_nonneg hC hC1 cB cU cg c
  refine ⟨as37LedgerC C C1 cB cU cg c * CΛ, by positivity,
    fun ε' h0 h1 n hn ctx L hσ hΔ hB ↦ ?_⟩
  refine (as37_ledger_le cB cU cg c hC hC1 h0 hn ctx L hσ hΔ hB).trans ?_
  have := mul_le_mul_of_nonneg_left (habs n hn ε' h0 h1) hK
  linarith

public theorem as37_expected_loop_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cg c : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p37Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ →
      ∀ (padS : Fin ctx.σ → ℕ → Draws33 ctx → List (Fin n))
        (padD : Fin ctx.σ → ℕ → Fin L.G → Draws33 ctx → List (Fin n))
        (ch : (Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) → Draws33 ctx →
          Fin ctx.rounds → ℕ),
      (∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
        ch t u j ≤ round37Charge (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L u j
          (fun s b ↦ pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (padS s) (padD s) j b u)) →
      ∀ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
        Cl * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨Cl, hCl, h⟩ := as37_ledger_asymptotic hε cB cU cg c hC hC1
  refine ⟨Cl, hCl, fun ε' h0 h1 n hn ctx L hσ hΔ hB hval padS padD ch hch t ↦ ?_⟩
  have hΔ1 : 1 ≤ ctx.Δ := hΔ ▸ p37Delta_pos hn
  exact (ld37_ledger_le _ cg c ctx L (by omega) hΔ1 hB hval padS padD ch hch t).trans
    (h ε' h0 h1 n hn ctx L hσ hΔ hB)

public theorem as37_smallTotal_le {n B c : ℕ} (hn : 1 ≤ n)
    (hB : B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((c * (2 * p37Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) +
        3217 * (Nat.log 2 (p37Delta n) + 1) * p37Delta n ^ 8 * n) : ℕ) : ℝ) ≤
      (c : ℝ) * (3294840 * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((17 : ℝ) / 9))) := by
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as37_param_facts hn
  have hℓ := p31_clog_le hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hb : (B : ℝ) * p37Delta n ≤ 24 * n * (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hB
  have hlog : (Nat.log 2 (p37Delta n) : ℝ) + 1 ≤ 4 * (Real.log n + 1) := by
    have h1 : Nat.log 2 (p37Delta n) ≤ Nat.log 2 (p37Delta n ^ 2) :=
      Nat.log_mono_right (Nat.le_self_pow (by norm_num) _)
    have h2 := as35_natLog_le hn (p37Delta_le_self n)
    have h1' : (Nat.log 2 (p37Delta n) : ℝ) ≤ (Nat.log 2 (p37Delta n ^ 2) : ℝ) := by
      exact_mod_cast h1
    linarith
  rw [hW]
  push_cast
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (p37Delta n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set Λ := Real.log n + 1
  set b := (B : ℝ)
  set N := (n : ℝ)
  set Lg := (Nat.log 2 (p37Delta n) : ℝ)
  have Y0 : 0 < Y := by linarith
  have D0 : 0 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have Lg0 : 0 ≤ Lg := Nat.cast_nonneg _
  have mono : ∀ k : ℕ, k ≤ 17 → Y ^ k ≤ Y ^ 17 := fun k hk ↦ pow_le_pow_right₀ hY1 hk
  have Y17 : 0 ≤ Y ^ 17 := by positivity
  have t1 : 2 * D ^ 4 * N ≤ 32 * Y ^ 17 := by
    have h4 : D ^ 4 * N ≤ (2 * Y) ^ 4 * N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0 hDY 4) N0
    have e : (2 * Y) ^ 4 * N = 16 * Y ^ 13 := by rw [hN]; ring
    have m := mono 13 (by norm_num)
    nlinarith only [h4, e, m]
  have t2 : b * N * ℓ ≤ 600 * (Λ ^ 2 * Y ^ 17) := by
    have step : b * N * ℓ * Y ≤ (24 * Y ^ 17 * ℓ ^ 2) * Y := by
      have h1 : b * N * ℓ * Y ≤ N * ℓ * (b * D) := by
        have := mul_le_mul_of_nonneg_left hYD (mul_nonneg (mul_nonneg b0 N0) ℓ0)
        linarith only [this]
      have h2 : N * ℓ * (b * D) ≤ N * ℓ * (24 * N * ℓ) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg N0 ℓ0)
      have h3 : N * ℓ * (24 * N * ℓ) = (24 * Y ^ 17 * ℓ ^ 2) * Y := by rw [hN]; ring
      linarith only [h1, h2, h3]
    have s := le_of_mul_le_mul_right step Y0
    have hℓ2 : ℓ ^ 2 ≤ 25 * Λ ^ 2 := by nlinarith only [hℓ, ℓ0]
    have := mul_le_mul_of_nonneg_left hℓ2 (by positivity : (0 : ℝ) ≤ 24 * Y ^ 17)
    linarith only [s, this]
  have t3 : 3217 * (Lg + 1) * D ^ 8 * N ≤ 3294208 * (Λ * Y ^ 17) := by
    have hD8 : D ^ 8 * N ≤ 256 * Y ^ 17 := by
      calc D ^ 8 * N ≤ (2 * Y) ^ 8 * N :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0 hDY 8) N0
        _ = 256 * Y ^ 17 := by rw [hN]; ring
    have h := mul_le_mul hlog hD8 (by positivity) (by positivity)
    have e : 3217 * (Lg + 1) * D ^ 8 * N = 3217 * ((Lg + 1) * (D ^ 8 * N)) := by ring
    have e2 : 3217 * (4 * Λ * (256 * Y ^ 17)) = 3294208 * (Λ * Y ^ 17) := by ring
    linarith only [h, e, e2]
  have hΛY : Λ * Y ^ 17 ≤ Λ ^ 2 * Y ^ 17 := by
    have : Λ ≤ Λ ^ 2 := by nlinarith only [Λ1]
    exact mul_le_mul_of_nonneg_right this Y17
  have hYY : Y ^ 17 ≤ Λ ^ 2 * Y ^ 17 := le_mul_of_one_le_left Y17 (one_le_pow₀ Λ1)
  have hsum : 2 * D ^ 4 * N + b * N * ℓ + 3217 * (Lg + 1) * D ^ 8 * N ≤
      3294840 * (Λ ^ 2 * Y ^ 17) := by
    linarith only [t1, t2, t3, hΛY, hYY]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

public theorem as37_smallSum_le {n : ℕ} (hn : 1 ≤ n) (L : StaticData74 n)
    (inj : Function.Injective L.bdAt)
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) (c : ℕ)
    (π S : Fin L.count → ℕ)
    (hπ : ∀ p, Small35 L (p37Delta n) p →
      π p ≤ ((L.pieceBd p).card * (4 * p37Delta n + 1) + 1) ^ 4)
    (hS : ∀ p, Small35 L (p37Delta n) p →
      S p ≤ 2592 * (Nat.log 2 (L.pieceBd p).card + 1) * p37Delta n ^ 4 * (L.pieceBd p).card ^ 4)
    (hB : L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L (p37Delta n) p),
        BeyondImp037SmallPattern.smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n
          (Nat.clog 2 (n + 2)) (π p) (S p) : ℕ) : ℝ) ≤
      (c : ℝ) * (3294840 * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((17 : ℝ) / 9))) := by
  have h := BeyondImp037SmallPattern.sum_smallPieceCost37_le L inj rep_bd rep_mem
    (c := c) (ℓ := Nat.clog 2 (n + 2)) (Δ := p37Delta n) π S hπ hS
  have h' : ((∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L (p37Delta n) p),
        BeyondImp037SmallPattern.smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n
          (Nat.clog 2 (n + 2)) (π p) (S p) : ℕ) : ℝ) ≤
      ((c * (2 * p37Delta n ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        3217 * (Nat.log 2 (p37Delta n) + 1) * p37Delta n ^ 8 * n) : ℕ) : ℝ) := by
    exact_mod_cast h
  exact h'.trans (as37_smallTotal_le hn hB)

end Asymp

section Prefix

open BeyondImp035Param BeyondImp035Prefix BeyondImp035Asymp BeyondImp036Asymp BeyondImp037Param

@[expose] public def produceSteps37 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p37Delta n)

@[expose] public def setupSteps37 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + setup31ExtraSteps n + pr37PatchSteps n

public theorem setupSteps37_le (n : ℕ) : setupSteps37 n ≤ 1471 * (n + 1) := by
  have h1 := setup74Steps_le n
  have h2 := p31Delta_le_self n
  have h3 := setup31ExtraSteps_le n
  have h4 := pr37PatchSteps_le n
  unfold setupSteps37 patchSteps31
  omega

public theorem pf37_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p37Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 9) ≤ 2 * (p37Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p37Delta n) ^ 9 := by
    have h1 := le_p37Delta_pow n
    have h2 : 1 ≤ p37Delta n ^ 9 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 9 = 512 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p37Delta n : ℝ)) ^ (9 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p37Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 9)
      ≤ ((2 * (p37Delta n : ℝ)) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p37Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pf37_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 9) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p37Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p37Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p37Delta n * p37Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) * (p37Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pf37_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) * (2 * (p37Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) * (p37Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem pf37_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 := as36_bfs_const_nonneg hC
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 9) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pf37_bdCount_rpow_le n
  have hsq : (bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
    have m1 := mul_le_mul hP hP P0 (by positivity)
    calc _ ≤ (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) * (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) := m1
      _ = C ^ 2 * (((n : ℝ) + 1) ^ (1 + ε / 2) * ((n : ℝ) + 1) ^ (1 + ε / 2)) := by ring
      _ = C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
          rw [← Real.rpow_add x0]
          congr 2
          ring
  have hsplit : ((n : ℝ) + 1) ^ (2 + ε) =
      ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 9) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 9)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem produceSteps37_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (produceSteps37 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 hε
  have C0 := as36_bfs_const_nonneg hC
  obtain ⟨Cb, Cb0, hCb⟩ := pf37_bdP_asymptotic hε
  refine ⟨140000 * C + 254604 * Cb, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p37Delta n)
  have hreal : (produceSteps37 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p37Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps37
    exact_mod_cast hnat
  have hexp : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hlin : (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    (hC n).trans (mul_le_mul_of_nonneg_left hexp C0)
  have hb := hCb n
  calc (produceSteps37 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) +
        254604 * (Cb * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) := by linarith
    _ = (140000 * C + 254604 * Cb) * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by ring

public theorem setupGeom37_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((setupSteps37 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := as36_bfs_const_nonneg hcL
  refine ⟨12498 * cL, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : setupSteps37 n + geomSteps74 n + 27 ≤ 12498 * bfsSteps74 1 n := by
    have s := setupSteps37_le n
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    have p := as36_succ_le_bfs n
    omega
  have hreal : ((setupSteps37 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤
      12498 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast hnat
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  have e : 12498 * cL * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) =
      12498 * (cL * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) := by ring
  rw [e]
  generalize ((setupSteps37 n + geomSteps74 n + 27 : ℕ) : ℝ) = X at hreal ⊢
  linarith

public theorem as37_produce_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (produceSteps37 n : ℝ) ≤ C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, C0, h⟩ := produceSteps37_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((17 : ℝ) / 9 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as37_setupGeom_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ((setupSteps37 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, C0, h⟩ := setupGeom37_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((17 : ℝ) / 9 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

end Prefix

end BeyondImp037Ledger

#print axioms BeyondImp037Ledger.legPieceCost37_eq
#print axioms BeyondImp037Ledger.legPieceCost33_eq_add
#print axioms BeyondImp037Ledger.conv37_work_le
#print axioms BeyondImp037Ledger.piece37LegCost_eq
#print axioms BeyondImp037Ledger.piece37Conv_eq
#print axioms BeyondImp037Ledger.views36Charge_eq_add
#print axioms BeyondImp037Ledger.vw33RepCharge_eq
#print axioms BeyondImp037Ledger.round37Charge_one_le
#print axioms BeyondImp037Ledger.round37Charge_le_split
#print axioms BeyondImp037Ledger.ld37_loop_le
#print axioms BeyondImp037Ledger.ld37_expected_loop_le
#print axioms BeyondImp037Ledger.ld37_expected_loop_le_tab
#print axioms BeyondImp037Ledger.roundDet37_le
#print axioms BeyondImp037Ledger.sum_roundDet37_le_nat
#print axioms BeyondImp037Ledger.roundDetAffine37_mono
#print axioms BeyondImp037Ledger.roundDetAffine37_scale
#print axioms BeyondImp037Ledger.detRoundNat37_eq_affine
#print axioms BeyondImp037Ledger.detRoundNat37_le
#print axioms BeyondImp037Ledger.runsBound37_nonneg
#print axioms BeyondImp037Ledger.ld37_ledger_le_of_runs
#print axioms BeyondImp037Ledger.ld37_ledger_le
#print axioms BeyondImp037Ledger.ld37_ledger_le_tab
#print axioms BeyondImp037Ledger.as37_param_facts
#print axioms BeyondImp037Ledger.as37_monos
#print axioms BeyondImp037Ledger.as37_Q
#print axioms BeyondImp037Ledger.as37_kappa_le
#print axioms BeyondImp037Ledger.as37CoefC_nonneg
#print axioms BeyondImp037Ledger.as37_coef_le
#print axioms BeyondImp037Ledger.as37DetC_nonneg
#print axioms BeyondImp037Ledger.as37_det_le
#print axioms BeyondImp037Ledger.as37DenseC_nonneg
#print axioms BeyondImp037Ledger.as37_dense_le
#print axioms BeyondImp037Ledger.as37BdC_nonneg
#print axioms BeyondImp037Ledger.as37_bd_le
#print axioms BeyondImp037Ledger.as37RunK_nonneg
#print axioms BeyondImp037Ledger.as37_runsBound_le
#print axioms BeyondImp037Ledger.as37RunC_nonneg
#print axioms BeyondImp037Ledger.as37_runs_le
#print axioms BeyondImp037Ledger.as37_Λ_mono
#print axioms BeyondImp037Ledger.as37_detH_le
#print axioms BeyondImp037Ledger.as37LedgerC_nonneg
#print axioms BeyondImp037Ledger.as37_ledger_le
#print axioms BeyondImp037Ledger.as37_absorb
#print axioms BeyondImp037Ledger.as37_ledger_asymptotic
#print axioms BeyondImp037Ledger.as37_expected_loop_asymptotic
#print axioms BeyondImp037Ledger.as37_smallTotal_le
#print axioms BeyondImp037Ledger.as37_smallSum_le
#print axioms BeyondImp037Ledger.setupSteps37_le
#print axioms BeyondImp037Ledger.pf37_succ_rpow_le_two_mul_delta
#print axioms BeyondImp037Ledger.pf37_bdCount_rpow_le
#print axioms BeyondImp037Ledger.pf37_bdP_asymptotic
#print axioms BeyondImp037Ledger.produceSteps37_asymptotic
#print axioms BeyondImp037Ledger.setupGeom37_asymptotic
#print axioms BeyondImp037Ledger.as37_produce_le
#print axioms BeyondImp037Ledger.as37_setupGeom_le
