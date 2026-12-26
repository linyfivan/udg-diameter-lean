module

public import BeyondImp037LedgerAudit
public import BeyondImp036WrapAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Total

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Ord BeyondImp033Ledger
  BeyondImp035Param BeyondImp035Prefix BeyondImp035Asymp BeyondImp036Asymp BeyondImp036Ledger
  BeyondImp036Driver BeyondImp036Wrap BeyondImp037Param BeyondImp037Ledger

section Overhead

@[expose] public def overhead37 {n : ℕ} (cg : ℕ) (ctx : Section74Context n) : ℕ :=
  (33 * table74Len ctx + 1) + 16 + (ctx.Δ ^ 2 * (28 * lay31D n + 28) + 3) +
    (cg * (ctx.activeRounds + 1) + (23 * n + 24))

public theorem as37_overhead_le {n : ℕ} (hn : 1 ≤ n) (cg : ℕ) (ctx : Section74Context n)
    (hσ : ctx.σ = 36) (hΔ : ctx.Δ = p37Delta n) :
    (overhead37 cg ctx : ℝ) ≤ (29200 + 12 * cg) * (n : ℝ) ^ ((17 : ℝ) / 9) := by
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as37_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, m_DN, -, m_D, m_N, Y17, -, -, -, -⟩ := as37_monos hY1 hYD hDY hN
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hlay : (lay31D n : ℝ) ≤ n := by exact_mod_cast as35_lay31D_le n
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hW]
  unfold overhead37 table74Len Section74Context.rounds
  rw [hσ]
  push_cast
  set Y := (n : ℝ) ^ ((1 : ℝ) / 9)
  set D := (ctx.Δ : ℝ)
  set A := (ctx.activeRounds : ℝ)
  set lay := (lay31D n : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  have D0 : 0 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have lay0 : 0 ≤ lay := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y := by linarith
  have hD2 : D ^ 2 ≤ 4 * Y ^ 2 := by
    calc D ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ D0 hDY 2
      _ = 4 * Y ^ 2 := by ring
  have hY11 : Y ^ 11 ≤ Y ^ 17 := pow_le_pow_right₀ hY1 (by norm_num)
  have t1 : 33 * ((5 * D + 1) * ((2 * 36 + 1) * N)) + 1 ≤ 28909 * Y ^ 17 := by
    have hDN1 : N ≤ D * N := le_mul_of_one_le_left N0 (by linarith)
    have e : (5 * D + 1) * ((2 * 36 + 1) * N) = 365 * (D * N) + 73 * N := by ring
    linarith only [e, hDN1, m_DN, Y17]
  have t2 : D ^ 2 * (28 * lay + 28) + 3 ≤ 227 * Y ^ 17 := by
    have h1 : 28 * lay + 28 ≤ 56 * N := by linarith only [hlay, x1]
    have h2 : D ^ 2 * (28 * lay + 28) ≤ (4 * Y ^ 2) * (56 * N) :=
      mul_le_mul hD2 h1 (by positivity) (by positivity)
    have e : (4 * Y ^ 2) * (56 * N) = 224 * Y ^ 11 := by rw [hN]; ring
    linarith only [h2, e, hY11, Y17]
  have t3 : cgR * (A + 1) + (23 * N + 24) ≤ (12 * cgR + 47) * Y ^ 17 := by
    have h1 : cgR * (A + 1) ≤ cgR * (12 * Y ^ 17) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA, m_D, Y17]) cg0
    linarith only [h1, m_N, x1, Y17]
  linarith only [t1, t2, t3, Y17]

end Overhead

section Shapes

@[expose] public def prefixShape37 (s n : ℕ) : ℕ :=
  setupSteps37 n + geomSteps74 n + produceSteps37 n + s + 27

@[expose] public def lateEarlyShape37 (n : ℕ) : ℕ :=
  setupSteps37 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

public theorem lateEarlyShape37_le (n : ℕ) : lateEarlyShape37 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := setupSteps37_le n
  have p := as36_succ_le_bfs n
  have e : lateEarlyShape37 n + setup74Steps n = lateEarlySteps74 n + setupSteps37 n := by
    unfold lateEarlyShape37 lateEarlySteps74
    omega
  omega

public theorem lateEarlyShape37_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlyShape37 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := as36_bfs_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : ((lateEarlyShape37 n : ℕ) : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlyShape37_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  nlinarith

public theorem as37_lateEarly_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (lateEarlyShape37 n : ℝ) ≤ C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, C0, h⟩ := lateEarlyShape37_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((17 : ℝ) / 9 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as37_prefix_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ,
      (prefixShape37 s n : ℝ) ≤ C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) + s := by
  obtain ⟨Cp, Cp0, hp⟩ := as37_produce_le hε
  obtain ⟨Cg, Cg0, hg⟩ := as37_setupGeom_le hε
  refine ⟨Cp + Cg, by positivity, fun n hn s ↦ ?_⟩
  have e : (prefixShape37 s n : ℝ) = ((setupSteps37 n + geomSteps74 n + 27 : ℕ) : ℝ) +
      (produceSteps37 n : ℝ) + (s : ℝ) := by
    unfold prefixShape37; push_cast; ring
  rw [e]
  have h1 := hp n hn
  have h2 := hg n hn
  have e2 : (Cp + Cg) * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) =
      Cp * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) + Cg * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by ring
  rw [e2]
  linarith

public theorem as37_prefix_le_of_small {ε : ℝ} (hε : 0 < ε) {Ks : ℝ} (hKs : 0 ≤ Ks) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : ℕ,
      (s : ℝ) ≤ Ks * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((17 : ℝ) / 9)) →
      (prefixShape37 s n : ℝ) ≤ C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨C, C0, h⟩ := as37_prefix_le hε
  obtain ⟨CΛ, hCΛ, habs⟩ := as37_absorb hε 2
  refine ⟨C + Ks * CΛ, by positivity, fun n hn s hs ↦ ?_⟩
  have ha := habs n hn 0 le_rfl (by linarith)
  rw [Real.rpow_zero, one_mul] at ha
  have hs' : (s : ℝ) ≤ Ks * (CΛ * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)) :=
    hs.trans (mul_le_mul_of_nonneg_left ha hKs)
  have h1 := h n hn s
  have e2 : (C + Ks * CΛ) * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) =
      C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) + Ks * (CΛ * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)) := by ring
  rw [e2]
  linarith

end Shapes

section Total

public theorem as37_total {ε : ℝ} (hε : 0 < ε) (cB cU cg c cgO : ℕ) {C C1 : ℝ} (hC : 0 ≤ C)
    (hC1 : 0 ≤ C1) {Ke : ℝ} (hKe : 0 ≤ Ke) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      (lateEarlyShape37 n : ℝ) ≤ Cst * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) ∧
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p37Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ∀ s k0 : ℕ, k0 ≤ prefixShape37 s n → ∀ X E : ℝ,
        X ≤ ledgerBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L →
        E ≤ Ke * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) →
        ((k0 + overhead37 cgO ctx : ℕ) : ℝ) + 2 * X + E ≤
          Cst * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) + s := by
  obtain ⟨Cp, Cp0, hp⟩ := as37_prefix_le hε
  obtain ⟨Ce, Ce0, he⟩ := as37_lateEarly_le hε
  obtain ⟨Cl, Cl0, hl⟩ := as37_ledger_asymptotic hε cB cU cg c hC hC1
  refine ⟨Cp + Ce + 2 * Cl + Ke + (29200 + 12 * cgO) + 1, by positivity,
    fun ε' h0 h1 n hn ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Z0 : 0 ≤ (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by positivity
  have hWZ : (n : ℝ) ^ ((17 : ℝ) / 9) ≤ (n : ℝ) ^ ((17 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  set Z := (n : ℝ) ^ ((17 : ℝ) / 9 + ε)
  have cg0 : (0 : ℝ) ≤ cgO := Nat.cast_nonneg _
  refine ⟨?_, fun ctx L hσ hΔ hB s k0 hk0 X E hX hE ↦ ?_⟩
  · have h1 := he n hn
    have h2 : Ce * Z ≤ (Cp + Ce + 2 * Cl + Ke + (29200 + 12 * cgO) + 1) * Z :=
      mul_le_mul_of_nonneg_right (by linarith) Z0
    linarith
  · have hpre : (k0 : ℝ) ≤ Cp * Z + s :=
      (by exact_mod_cast hk0 : (k0 : ℝ) ≤ prefixShape37 s n).trans (hp n hn s)
    have hov := as37_overhead_le hn cgO ctx hσ hΔ
    have hov' : (29200 + 12 * (cgO : ℝ)) * (n : ℝ) ^ ((17 : ℝ) / 9) ≤ (29200 + 12 * cgO) * Z :=
      mul_le_mul_of_nonneg_left hWZ (by positivity)
    have hX' : X ≤ Cl * Z := hX.trans (hl ε' h0 h1 n hn ctx L hσ hΔ hB)
    have e : ((k0 + overhead37 cgO ctx : ℕ) : ℝ) = (k0 : ℝ) + (overhead37 cgO ctx : ℝ) := by
      push_cast; ring
    rw [e]
    have e2 : (Cp + Ce + 2 * Cl + Ke + (29200 + 12 * cgO) + 1) * Z =
        Cp * Z + Ce * Z + 2 * (Cl * Z) + Ke * Z + (29200 + 12 * cgO) * Z + Z := by ring
    rw [e2]
    have : 0 ≤ Ce * Z := mul_nonneg Ce0 Z0
    linarith only [hpre, hov, hov', hX', hE, this, Z0]

public theorem as37_total_direct {ε : ℝ} (hε : 0 < ε) (cB cU cg c cgO : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p37Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → ∀ s : ℕ,
        (prefixShape37 s n : ℝ) + (overhead37 cgO ctx : ℝ) +
            2 * ledgerBound37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L ≤
          Cst * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) + s := by
  obtain ⟨Cst, hCst, h⟩ := as37_total hε cB cU cg c cgO hC hC1 (le_refl (0 : ℝ))
  refine ⟨Cst, hCst, fun ε' h0 h1 n hn ctx L hσ hΔ hB s ↦ ?_⟩
  have := (h ε' h0 h1 n hn).2 ctx L hσ hΔ hB s (prefixShape37 s n) le_rfl _ 0 le_rfl
    (by rw [zero_mul])
  push_cast at this
  linarith

end Total

section Wrap

public theorem wrap37_arith
    {c P l L SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hc : 2 * P + 4000 ≤ c) (hl : 1 ≤ l) (hL : 1 ≤ L) (hQ : Q ≤ G) (hSR : SR ≤ SΛ)
    (hE1 : E1 ≤ SC) (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1) (hZ : Z ≤ (P + 510) * Y)
    (hSE : SE ≤ (Q + 2 * P + 370) * SR + 4000 * E1 + GF + D0 + (P + 570 * l + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * (l * Y)) (hM3 : M3 = (P + 3400) * L * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (c * L * (SΛ + SC) + c * l * (Y + BU) + G * SΛ + GF + (V + D1)) := by
  have hcL : c ≤ c * L := Nat.le_mul_of_pos_right c hL
  have hPl : P ≤ P * l := Nat.le_mul_of_pos_right P hl
  have hcl : (2 * P + 4000) * l ≤ c * l := Nat.mul_le_mul_right l hc
  have ecl : (2 * P + 4000) * l = 2 * (P * l) + 4000 * l := by ring
  have k1 : (P + 3400) * L ≤ c * L := Nat.mul_le_mul_right _ (by omega)
  have k2 : Q + 2 * P + 370 ≤ G + c * L := by omega
  have k3 : 4000 ≤ c * L := by omega
  have k4 : P + 570 * l + 76 ≤ c * l := by omega
  have k5 : (P + 510) + 1000 * l ≤ c * l := by omega
  have q1 : (P + 3400) * L * (SΛ + SC) ≤ c * L * (SΛ + SC) := Nat.mul_le_mul_right (SΛ + SC) k1
  have q2 : (Q + 2 * P + 370) * SR ≤ (G + c * L) * SΛ := Nat.mul_le_mul k2 hSR
  have q3 : 4000 * E1 ≤ c * L * SC := Nat.mul_le_mul k3 hE1
  have q4 : (P + 570 * l + 76) * BU ≤ c * l * BU := Nat.mul_le_mul_right BU k4
  have q5 : ((P + 510) + 1000 * l) * Y ≤ c * l * Y := Nat.mul_le_mul_right Y k5
  have e2 : (G + c * L) * SΛ = G * SΛ + c * L * SΛ := by ring
  have e3 : c * L * (SΛ + SC) = c * L * SΛ + c * L * SC := by ring
  have e5 : ((P + 510) + 1000 * l) * Y = (P + 510) * Y + 1000 * (l * Y) := by ring
  have e6 : c * l * (Y + BU) = c * l * Y + c * l * BU := by ring
  have a23 : (Q + 2 * P + 370) * SR + 4000 * E1 ≤ G * SΛ + c * L * (SΛ + SC) := by omega
  have a45 : (P + 570 * l + 76) * BU + Z + Gl ≤ c * l * (Y + BU) := by omega
  subst hM3
  omega

public theorem wrap37_arith_pow
    {c P l e SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hc : 2 * P + 4000 ≤ c) (hl : 1 ≤ l) (hQ : Q ≤ G) (hSR : SR ≤ SΛ)
    (hE1 : E1 ≤ SC) (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1) (hZ : Z ≤ (P + 510) * Y)
    (hSE : SE ≤ (Q + 2 * P + 370) * SR + 4000 * E1 + GF + D0 + (P + 570 * l + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * (l * Y)) (hM3 : M3 = (P + 3400) * l ^ e * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (c * l ^ e * (SΛ + SC) + c * l * (Y + BU) + G * SΛ + GF + (V + D1)) :=
  wrap37_arith hc hl (Nat.one_le_pow _ _ hl) hQ hSR hE1 hV0 hCA hD hZ hSE hGl hM3

public theorem wrap36_arith_of_wrap37
    {c P l SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hc : 2 * P + 4000 ≤ c) (hl : 1 ≤ l) (hQ : Q ≤ G) (hSR : SR ≤ SΛ) (hE1 : E1 ≤ SC)
    (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1) (hZ : Z ≤ (P + 510) * Y)
    (hSE : SE ≤ (Q + 2 * P + 370) * SR + 4000 * E1 + GF + D0 + (P + 570 * l + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * (l * Y)) (hM3 : M3 = (P + 3400) * l * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (c * l * (SΛ + SC) + c * l * (Y + BU) + G * SΛ + GF + (V + D1)) := by
  have h := wrap37_arith_pow (e := 1) (M3 := M3) hc hl hQ hSR hE1 hV0 hCA hD hZ hSE hGl
    (by rw [pow_one]; exact hM3)
  rwa [pow_one] at h

public theorem wrap37_arith_one_eq_wrap36
    {c P l SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hc : 2 * P + 4000 ≤ c) (hl : 1 ≤ l) (hQ : Q ≤ G) (hSR : SR ≤ SΛ) (hE1 : E1 ≤ SC)
    (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1) (hZ : Z ≤ (P + 510) * Y)
    (hSE : SE ≤ (Q + 2 * P + 370) * SR + 4000 * E1 + GF + D0 + (P + 570 * l + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * (l * Y)) (hM3 : M3 = (P + 3400) * l ^ 1 * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (c * l ^ 1 * (SΛ + SC) + c * l * (Y + BU) + G * SΛ + GF + (V + D1)) := by
  rw [pow_one] at hM3 ⊢
  exact wrap36_arith hc hl hQ hSR hE1 hV0 hCA hD hZ hSE hGl hM3

end Wrap

section Cache

variable {n : ℕ}

public theorem sparseCache36_le_views37Det (T : ℕ → ℕ) {cg : ℕ} (hcg : 175 ≤ cg)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (j : ℕ) :
    sparseCache36Cost T ctx ≤ views37Det T cg ctx j := by
  have hc : 3 * ctx.σ - 1 ≤ views33OrderCount ctx.σ j := by
    unfold views33OrderCount; omega
  have ho : 4 * ctx.Δ ^ 2 ≤ ordCost33 T n (ctx.Δ ^ 2) := by
    unfold ordCost33
    nlinarith [Nat.zero_le (ordBodyCost33 T n)]
  have h1 : 65 * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views37Det T cg ctx j := by
    unfold views37Det; omega
  unfold sparseCache36Cost
  omega

public theorem sparseCache36_le_views37Charge (T : ℕ → ℕ) {cg : ℕ} (hcg : 175 ≤ cg)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (L : StaticData74 n) (j : Fin ctx.rounds) :
    sparseCache36Cost T ctx ≤ views37Charge T cg ctx L j := by
  have h := sparseCache36_le_views37Det T hcg ctx hσ (j : ℕ)
  unfold views37Charge
  omega

end Cache

end BeyondImp037Total

#print axioms BeyondImp037Total.as37_overhead_le
#print axioms BeyondImp037Total.lateEarlyShape37_le
#print axioms BeyondImp037Total.lateEarlyShape37_asymptotic
#print axioms BeyondImp037Total.as37_lateEarly_le
#print axioms BeyondImp037Total.as37_prefix_le
#print axioms BeyondImp037Total.as37_prefix_le_of_small
#print axioms BeyondImp037Total.as37_total
#print axioms BeyondImp037Total.as37_total_direct
#print axioms BeyondImp037Total.wrap37_arith
#print axioms BeyondImp037Total.wrap37_arith_pow
#print axioms BeyondImp037Total.wrap36_arith_of_wrap37
#print axioms BeyondImp037Total.wrap37_arith_one_eq_wrap36
#print axioms BeyondImp037Total.sparseCache36_le_views37Det
#print axioms BeyondImp037Total.sparseCache36_le_views37Charge
