module

public import BeyondImp037DriverAudit
public import BeyondImp037TotalAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Wrap

open scoped ENNReal
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035DriverRd BeyondImp033Charge
  BeyondImp033Bridge BeyondImp033Ledger BeyondImp035Ledger BeyondImp036Runs BeyondImp036Ledger
  BeyondImp036Piece BeyondImp036Driver BeyondImp036Sparse BeyondImp035Driver31 UDG.Spec
  BeyondImp036Wrap BeyondImp037Ledger BeyondImp037Total BeyondImp037ConvCharge
  BeyondImp037Piece BeyondImp037Driver BeyondImp037Param

section Quantities

variable {n : ℕ}

@[expose] public noncomputable def wLeg37 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) : ℕ :=
  ∑ p ∈ selected35 ctx L, piece37LegCost ctx L ctx.Δ u j p (pi36R ctx L j u)

@[expose] public noncomputable def wCnt37 (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) : ℕ :=
  ∑ p ∈ selected35 ctx L, piece36CallCount ctx L ctx.Δ j p * (n + 1)

@[expose] public noncomputable def wRuns37 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) : ℕ :=
  ∑ p ∈ selected35 ctx L, piece36Runs ctx L ctx.Δ u j p (pi36R ctx L j u)

@[expose] public noncomputable def wY37 (ctx : Section74Context n) (L : StaticData74 n) : ℕ :=
  (ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)

@[expose] public noncomputable def wDense37 (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  ctx.σ * ∑ p ∈ selected35 ctx L, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
    (∑ p ∈ selected35 ctx L, ∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card) *
      ordCost33 T n ctx.Δ

@[expose] public noncomputable def wExtra37 (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx) : ℕ :=
  ∑ p ∈ selected35 ctx L, piece36Extra cg T ctx L u j p (D p).tr (D p).bdCost (D p).next

@[expose] public noncomputable def wGlue37 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  ∑ p ∈ selected35 ctx L, rdGlue31 L j p + (101 * L.count + 72 * n + 216)

public theorem sum_piece37Conv_eq (ctx : Section74Context n) (L : StaticData74 n) (cg c : ℕ)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    ∑ p ∈ selected35 ctx L, piece37Conv ctx L ctx.Δ cg c u j p (pi36R ctx L j u) =
      cg * (lg31 n + 1) ^ c * (wLeg37 ctx L u j + wCnt37 ctx L j) := by
  unfold wLeg37 wCnt37
  rw [Finset.sum_congr rfl fun p _ ↦ piece37Conv_eq ctx L ctx.Δ cg c u j p (pi36R ctx L j u),
    ← Finset.mul_sum, ← Finset.sum_add_distrib]

public theorem round37Charge_wrap_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round37Charge K cg 2 ctx L u j (pi36R ctx L j u) =
      cg * (lg31 n + 1) ^ 2 * (wLeg37 ctx L u j + wCnt37 ctx L j) +
        cg * (lg31 n + 1) * (wY37 ctx L + bdUpdates35 ctx L j) +
        (K.Qg + K.Ag + K.cU) * wLeg37 ctx L u j + geoFix35 K ctx L +
        (views37Det K.T cg ctx j +
          ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 K.T cg n ctx.Δ) := by
  unfold round37Charge views37Charge
  rw [sum_piece37Conv_eq]
  rfl

end Quantities

section Machine

variable {n : ℕ}

public theorem round37MachineCost_split {point : Fin n → ℝ × ℝ} (cgV cgP : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) :
    round37MachineCost cgV cgP T ctx L u j D ≤
      views37Det T cgV ctx j + sparseCache36Cost T ctx +
        ((convCoef37 + 3400) * (lg31 n + 1) ^ 2 * (wLeg37 ctx L u j + wCnt37 ctx L j) +
          wExtra37 cgP T ctx L u j D) + wGlue37 ctx L j := by
  have hrec := round37MachineCost_reconcile cgV cgP T ctx L hv u j D
  rw [Finset.sum_add_distrib] at hrec
  have e1 : ∑ p ∈ selected35 ctx L,
      piece36Calls ctx L ctx.Δ u j p
        (fun t b ↦ pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
          (fun _ _ _ ↦ []) j b u)
        (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta) =
      ∑ p ∈ selected35 ctx L, piece37Conv ctx L ctx.Δ (convCoef37 + 3400) 2 u j p
        (pi36R ctx L j u) := rfl
  have e2 := sum_piece37Conv_eq ctx L (convCoef37 + 3400) 2 u j
  have e3 : wExtra37 cgP T ctx L u j D = ∑ p ∈ selected35 ctx L,
      piece36Extra cgP T ctx L u j p (D p).tr (D p).bdCost (D p).next := rfl
  have e4 : wGlue37 ctx L j =
      ∑ p ∈ selected35 ctx L, rdGlue31 L j p + (101 * L.count + 72 * n + 216) := rfl
  omega

end Machine

section Facts

variable {n : ℕ}

public theorem views37Det_mono (T : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) (ctx : Section74Context n)
    (j : ℕ) : views37Det T a ctx j ≤ views37Det T b ctx j := by
  unfold views37Det
  have h1 := Nat.mul_le_mul_left (views33OrderCount ctx.σ j)
    (Nat.add_le_add_left hab (ordCost33 T n (ctx.Δ ^ 2)))
  have h2 := Nat.mul_le_mul_right (n + 1) hab
  have h3 := Nat.mul_le_mul_right (ctx.σ + 1) hab
  omega

public theorem wRuns37_le_wLeg37 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) : wRuns37 ctx L u j ≤ wLeg37 ctx L u j := by
  unfold wRuns37 wLeg37
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [piece37LegCost_eq]
  omega

public theorem wCnt37_ge (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) :
    (selected35 ctx L).card * (ctx.σ * (n + 1)) ≤ wCnt37 ctx L j := by
  unfold wCnt37
  calc (selected35 ctx L).card * (ctx.σ * (n + 1)) = ∑ _p ∈ selected35 ctx L, ctx.σ * (n + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun p _ ↦
        Nat.mul_le_mul_right _ (sigma_le_piece36CallCount ctx L ctx.Δ j p)

public theorem wZ37_le (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n) :
    (selected35 ctx L).card * ((cg + 510) * ((ctx.σ + 1) * (n + 1))) ≤ (cg + 510) * wY37 ctx L := by
  unfold wY37
  have e : (cg + 510) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)) =
      (selected35 ctx L).card * ((cg + 510) * ((ctx.σ + 1) * (n + 1))) +
        (cg + 510) * ((ctx.σ + 1) * (n + 1)) := by ring
  omega

public theorem wGlue37_le {point : Fin n → ℝ × ℝ} (ctx : Section74Context n) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (j : ℕ) : wGlue37 ctx L j ≤ 1000 * ((lg31 n + 1) * wY37 ctx L) := by
  have h := dr_cost_glue35 (kI := 13) (kH := 72 * n + 200) (l := lg31 n) (σ := ctx.σ)
    le_rfl le_rfl (round36_glue_le ctx L j) hv.count_le
  unfold wGlue37 wY37
  omega

public theorem wDense37_le {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ) {cg : ℕ} (hcg : 198 ≤ cg)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (j : Fin ctx.rounds) :
    wDense37 T ctx L j ≤ ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 T cg n ctx.Δ :=
  dense36_le T hcg ctx L hv j (selected35 ctx L)

public theorem wExtra37_le (K : RoundConsts74) (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L, Piece36Ok K ctx L u j p (D p)) :
    wExtra37 cg T ctx L u j D ≤
      (K.Qg + K.Ag + 2 * cg + 370) * wRuns37 ctx L u j +
        4000 * ((selected35 ctx L).card * (ctx.σ * (n + 1))) + geoFix35 K ctx L +
        wDense37 T ctx L j + (cg + 570 * (lg31 n + 1) + 76) * bdUpdates35 ctx L j +
        (selected35 ctx L).card * ((cg + 510) * ((ctx.σ + 1) * (n + 1))) := by
  have hE := Finset.sum_le_sum fun p hp ↦
    piece36Extra_le K cg T ctx L u j p (D p) (hD p hp) (pi36R ctx L j u)
  refine hE.trans (le_of_eq ?_)
  have hgeo : ctx.σ * ∑ p ∈ selected35 ctx L, geo33 K L p = geoFix35 K ctx L := by
    unfold geoFix35 geo33; rfl
  have hbd : ∑ p ∈ selected35 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s univ).card = bdUpdates35 ctx L j := by
    unfold bdUpdates35; rfl
  rw [← hgeo, ← hbd]
  unfold wRuns37 wDense37
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    smul_eq_mul]
  ring

end Facts

section Wrap

variable {n : ℕ}

public theorem round37MachineCost_le_charge {point : Fin n → ℝ × ℝ} (K : RoundConsts74)
    {cgV cgP cgStar : ℕ} {T : ℕ → ℕ} (hT : K.T = T) (hc : 2 * cgP + 4000 ≤ cgStar)
    (hcP : convCoef37 ≤ cgP) (hcV : cgV ≤ cgStar) (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L, Piece36Ok K ctx L u j p (D p)) :
    round37MachineCost cgV cgP T ctx L u j D ≤
      2 * round37Charge K cgStar 2 ctx L u j (pi36R ctx L j u) := by
  subst hT
  have key := wrap37_arith_pow (e := 2) (c := cgStar) (P := cgP) (l := lg31 n + 1)
    (SΛ := wLeg37 ctx L u j) (SC := wCnt37 ctx L j) (SR := wRuns37 ctx L u j)
    (E1 := (selected35 ctx L).card * (ctx.σ * (n + 1))) (Y := wY37 ctx L)
    (BU := bdUpdates35 ctx L j) (GF := geoFix35 K ctx L)
    (V := views37Det K.T cgStar ctx j) (V0 := views37Det K.T cgV ctx j)
    (CA := sparseCache36Cost K.T ctx) (D0 := wDense37 K.T ctx L j)
    (D1 := ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 K.T cgStar n ctx.Δ)
    (Q := K.Qg + K.Ag) (G := K.Qg + K.Ag + K.cU) (Gl := wGlue37 ctx L j)
    (SE := wExtra37 cgP K.T ctx L u j D)
    (M3 := (cgP + 3400) * (lg31 n + 1) ^ 2 * (wLeg37 ctx L u j + wCnt37 ctx L j))
    (Z := (selected35 ctx L).card * ((cgP + 510) * ((ctx.σ + 1) * (n + 1))))
    hc (by omega) (by omega) (wRuns37_le_wLeg37 ctx L u j) (wCnt37_ge ctx L j)
    (views37Det_mono K.T hcV ctx j) (sparseCache36_le_views37Det K.T (by omega) ctx hσ j)
    (wDense37_le K.T (by omega) ctx L hv j) (wZ37_le cgP ctx L)
    (wExtra37_le K cgP K.T ctx L u j D hD) (wGlue37_le ctx L hv j) rfl
  have hsplit := round37MachineCost_split cgV cgP K.T ctx L hv u j D
  have hM : (convCoef37 + 3400) * (lg31 n + 1) ^ 2 * (wLeg37 ctx L u j + wCnt37 ctx L j) ≤
      (cgP + 3400) * (lg31 n + 1) ^ 2 * (wLeg37 ctx L u j + wCnt37 ctx L j) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcP 3400))
  rw [round37Charge_wrap_eq]
  omega

end Wrap

section Concrete

variable {n : ℕ}

@[expose] public def cgS37 : ℕ := cgStar36 cgP37

public theorem cgS37_eq : cgS37 = 189000 := by
  unfold cgS37 cgStar36
  rw [cgP37_eq]

public theorem cgS37_facts :
    2 * cgP37 + 4000 ≤ cgS37 ∧ convCoef37 ≤ cgP37 ∧ cgV33 ≤ cgS37 ∧
      convCoef37 + 3400 ≤ cgS37 := by
  have h := cgP37_facts
  refine ⟨le_rfl, h.2.1, cgV33_le_cgStar36 cgP37, ?_⟩
  unfold cgS37 cgStar36
  omega

public theorem round37MachineCost_le_charge_concrete {point : Fin n → ℝ × ℝ} {cgP : ℕ}
    (hcP : convCoef37 ≤ cgP) (C C1 ε : ℝ) (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L,
      Piece36Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (D p)) :
    round37MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j D ≤
      2 * round37Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) 2
        ctx L u j (pi36R ctx L j u) :=
  round37MachineCost_le_charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
    (T := bfsSteps74 bs74CB) rfl (cgStar36_ge cgP) hcP (cgV33_le_cgStar36 cgP) ctx (by omega) L
    hv u j D hD

public theorem round37MachineCost_le_charge_cgP37 {point : Fin n → ℝ × ℝ} (C C1 ε : ℝ)
    (ctx : Section74Context n) (hσ : ctx.σ = 36) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L,
      Piece36Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (D p)) :
    round37MachineCost cgV33 cgP37 (bfsSteps74 bs74CB) ctx L u j D ≤
      2 * round37Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) cgS37 2
        ctx L u j (pi36R ctx L j u) :=
  round37MachineCost_le_charge_concrete cgS37_facts.2.1 C C1 ε ctx hσ L hv u j D hD

end Concrete

section Loop

variable {n : ℕ}

@[expose] public noncomputable def loop37Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) : ℕ :=
  ∑ j : Fin ctx.rounds,
    (if (j : ℕ) < ctx.activeRounds then round37Charge K cg 2 ctx L u j (pi36R ctx L j u) else 0)

@[expose] public noncomputable def loop37Cost (K : RoundConsts74) (cS cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) : ℕ :=
  cg * (ctx.activeRounds + 1) + 2 * loop37Charge K cS ctx L u

end Loop

public theorem rounds37_charged {cgP cg : ℕ} (hcg : convCoef37 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) →
    ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) →
    ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
      (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
      32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
      RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
      MemSpec rounds37 m fun k m' ↦
        Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
        FrameOn (loop31Writes n) m m' ∧
        k ≤ loop37Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg ctx L
          u := by
  intro hbfs hR n ctx L raw u j0 ans0 m h32 hj0 hans hΔ2 rs
  have h2000 : 2000 ≤ cgP := le_trans (by unfold convCoef37; omega) hcg
  have hσ : ctx.σ = 36 := rs.static.sigma_eq
  have hv := rs.static.valid
  refine MemSpec.mono (rounds37_spec h2000 h16 rep Cpos C1pos lin hbfs hR ctx L raw u j0 ans0 m
    h32 hj0 hans hΔ2 rs) ?_
  rintro k m' ⟨hA, hS, hF, Ds, hDs, hk⟩
  refine ⟨hA, hS, hF, hk.trans ?_⟩
  have hsum : ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round37MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) ≤
      ∑ j : Fin ctx.rounds, 2 * (if (j : ℕ) < ctx.activeRounds then
        round37Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) 2 ctx L
          u j (pi36R ctx L j u) else 0) :=
    Finset.sum_le_sum fun j _ ↦ by
      split_ifs with h
      · exact round37MachineCost_le_charge_concrete hcg C C1 ε ctx hσ L hv u j (Ds j) (hDs j h)
      · exact le_rfl
  rw [← Finset.mul_sum] at hsum
  unfold loop37Cost loop37Charge
  omega

public theorem rounds37_charged_cgP37 {cg : ℕ} (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) →
    ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) →
    ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
      (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
      32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
      RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
      MemSpec rounds37 m fun k m' ↦
        Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
        FrameOn (loop31Writes n) m m' ∧
        k ≤ loop37Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) cgS37 cg ctx L u :=
  rounds37_charged cgS37_facts.2.1 h16 rep Cpos C1pos lin

section Expect

variable {n : ℕ}

public theorem loop37Cost_uavg_le (K : RoundConsts74) (cS cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ) :
    uavg (fun u : Draws33 ctx ↦ (loop37Cost K cS cg ctx L u : ℝ)) ≤
      ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * ledgerBound37 K cS 2 ctx L := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have h := ld37_ledger_le K cS 2 ctx L hn hΔ hB hval (fun _ _ _ ↦ []) (fun _ _ _ _ ↦ [])
    (fun _ u j ↦ round37Charge K cS 2 ctx L u j (pi36R ctx L j u)) (fun _ _ _ _ ↦ le_rfl)
    (fun _ ↦ false)
  have h' : uavg (fun u : Draws33 ctx ↦ ((loop37Charge K cS ctx L u : ℕ) : ℝ)) ≤
      ledgerBound37 K cS 2 ctx L := h
  have e : (fun u : Draws33 ctx ↦ (loop37Cost K cS cg ctx L u : ℝ)) =
      fun u ↦ ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) +
        (2 : ℝ) * ((loop37Charge K cS ctx L u : ℕ) : ℝ) := by
    funext u
    unfold loop37Cost
    push_cast
    ring
  rw [e, uavg_add, uavg_const, uavg_mul_left]
  linarith

public theorem loop37Cost_expect_le (K : RoundConsts74) (cS cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ) (r : ℕ) :
    ∑ _t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
        (∏ k, bernProb n r (_t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ (loop37Cost K cS cg ctx L u : ℝ))) ≤
      ENNReal.ofReal (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) +
        2 * ledgerBound37 K cS 2 ctx L) := by
  show tableExp n r _ (fun _ ↦ _) ≤ _
  rw [tableExp_const]
  exact ENNReal.ofReal_le_ofReal (loop37Cost_uavg_le K cS cg ctx L hn hΔ hB hval)

public theorem loop37Cost_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cS cg : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p37Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ →
      uavg (fun u : Draws33 ctx ↦
          (loop37Cost (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cS cg ctx L u : ℝ)) ≤
        ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * (Cl * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)) := by
  obtain ⟨Cl, hCl, h⟩ := as37_ledger_asymptotic hε cB cU cS 2 hC hC1
  refine ⟨Cl, hCl, fun ε' h0 h1 n hn ctx L hσ hΔ hB hval ↦ ?_⟩
  have hΔ1 : 1 ≤ ctx.Δ := hΔ ▸ p37Delta_pos hn
  have a := loop37Cost_uavg_le (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cS cg ctx L
    (by omega) hΔ1 hB hval
  have b := h ε' h0 h1 n hn ctx L hσ hΔ hB
  linarith

end Expect

public theorem main37_ledger {cgP cg : ℕ} (hcg : convCoef37 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    (BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) →
      ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) →
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
        (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
        32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
        RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
        MemSpec rounds37 m fun k m' ↦
          Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
          FrameOn (loop31Writes n) m m' ∧
          k ≤ loop37Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg
            ctx L u) ∧
    (∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n), 0 < n → 1 ≤ ctx.Δ →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ → ∀ r : ℕ,
      ∑ _t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
          (∏ k, bernProb n r (_t k)) *
          ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦
            (loop37Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg ctx L
              u : ℝ))) ≤
        ENNReal.ofReal (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) +
          2 * ledgerBound37 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) 2
            ctx L)) :=
  ⟨rounds37_charged hcg h16 rep Cpos C1pos lin, fun ctx L hn hΔ hB hval r ↦
    loop37Cost_expect_le _ _ cg ctx L hn hΔ hB hval r⟩

end BeyondImp037Wrap

#print axioms BeyondImp037Wrap.sum_piece37Conv_eq
#print axioms BeyondImp037Wrap.round37Charge_wrap_eq
#print axioms BeyondImp037Wrap.round37MachineCost_split
#print axioms BeyondImp037Wrap.views37Det_mono
#print axioms BeyondImp037Wrap.wRuns37_le_wLeg37
#print axioms BeyondImp037Wrap.wCnt37_ge
#print axioms BeyondImp037Wrap.wZ37_le
#print axioms BeyondImp037Wrap.wGlue37_le
#print axioms BeyondImp037Wrap.wDense37_le
#print axioms BeyondImp037Wrap.wExtra37_le
#print axioms BeyondImp037Wrap.round37MachineCost_le_charge
#print axioms BeyondImp037Wrap.cgS37_eq
#print axioms BeyondImp037Wrap.cgS37_facts
#print axioms BeyondImp037Wrap.round37MachineCost_le_charge_concrete
#print axioms BeyondImp037Wrap.round37MachineCost_le_charge_cgP37
#print axioms BeyondImp037Wrap.rounds37_charged
#print axioms BeyondImp037Wrap.rounds37_charged_cgP37
#print axioms BeyondImp037Wrap.loop37Cost_uavg_le
#print axioms BeyondImp037Wrap.loop37Cost_expect_le
#print axioms BeyondImp037Wrap.loop37Cost_asymptotic
#print axioms BeyondImp037Wrap.main37_ledger
