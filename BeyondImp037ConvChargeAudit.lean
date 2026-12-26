module

public import BeyondImp037ConvEndAudit
public import BeyondImp037SelectAudit
public import BeyondImp037LedgerAudit
public import BeyondImp037TotalAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037ConvCharge

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Spec BeyondImp033Charge
  BeyondImp037Ledger BeyondImp037ConvEnd BeyondImp037Total

public theorem lg31_eq_clog (n : ℕ) : lg31 n = Nat.clog 2 (n + 2) := rfl

section Call

@[expose] public def convGlue37 : ℕ := 2000

@[expose] public def convCoef37 : ℕ := 36100

@[expose] public def convCore37 (n Ls Lt : ℕ) : ℕ :=
  16400 * ((n + 1) + (lg31 n + 1) ^ 2 * (1 + Ls + Lt))

@[expose] public def convCallCost37 (n N Ls Lt : ℕ) : ℕ :=
  (308 * n + 400) + (300 * n + 450 + (44 * N + 43)) + convCore37 n Ls Lt +
    300 * (n + 1 + Lt) + (44 * N + 43) + convGlue37

public theorem conv37Cost_le_core {n mr N Ls Lt : ℕ} (hN : N ≤ n)
    (hmr : mr ≤ 2 ^ Nat.clog 2 (n + 2)) :
    conv37Cost (2 ^ Nat.clog 2 (n + 2)) mr N (Nat.clog 2 (n + 2)) (wordWidth 6 n) Ls Lt ≤
      convCore37 n Ls Lt :=
  conv37Core_cost_le hN hmr le_rfl

public theorem convCall37_phases_le {n N Ls Lt k₁ k₂ k₃ k₄ k₅ g : ℕ}
    (h₁ : k₁ ≤ 308 * n + 400) (h₂ : k₂ ≤ 300 * n + 450 + (44 * N + 43))
    (h₃ : k₃ ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 * (1 + Ls + Lt)))
    (h₄ : k₄ ≤ 300 * (n + 1 + Lt)) (h₅ : k₅ ≤ 44 * N + 43) (hg : g ≤ convGlue37) :
    k₁ + k₂ + k₃ + k₄ + k₅ + g ≤ convCallCost37 n N Ls Lt := by
  unfold convCallCost37 convCore37
  rw [lg31_eq_clog]
  omega

public theorem convCallCost37_le (n N Ls Lt : ℕ) :
    convCallCost37 n N Ls Lt ≤ convCoef37 * (lg31 n + 1) ^ 2 * (1 + n + N + Ls + Lt) := by
  unfold convCallCost37 convCore37 convGlue37 convCoef37
  have hQ : 1 ≤ (lg31 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (lg31 n + 1) ^ 2 = Q at *
  have e1 : 36100 * Q * (1 + n + N + Ls + Lt) =
      36100 * Q + 36100 * (Q * n) + 36100 * (Q * N) + 36100 * (Q * Ls) + 36100 * (Q * Lt) := by
    ring
  have e2 : Q * (1 + Ls + Lt) = Q + Q * Ls + Q * Lt := by ring
  have a1 : n ≤ Q * n := Nat.le_mul_of_pos_left _ (by omega)
  have a2 : N ≤ Q * N := Nat.le_mul_of_pos_left _ (by omega)
  have a3 : Lt ≤ Q * Lt := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1, e2]
  generalize Q * n = A at *
  generalize Q * N = B at *
  generalize Q * Ls = D at *
  generalize Q * Lt = E at *
  omega

variable {n : ℕ}

public theorem convCall37_le_charge (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    convCallCost37 n (pieceGround74 ctx L p).card (∑ v ∈ I, ch31Runs ctx L j p f so v)
        (∑ v ∈ I, ch31Runs ctx L j p f ta v) ≤
      conv37Charge convCoef37 2 ctx L j p f I so ta := by
  refine (convCallCost37_le _ _ _ _).trans (le_of_eq ?_)
  unfold conv37Charge legPieceCost37
  ring

public theorem convCall37Runs_le_charge (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) {k₁ k₂ k₃ k₄ k₅ g : ℕ}
    (h₁ : k₁ ≤ 308 * n + 400)
    (h₂ : k₂ ≤ 300 * n + 450 + (44 * (pieceGround74 ctx L p).card + 43))
    (h₃ : k₃ ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 *
      (1 + ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v)))
    (h₄ : k₄ ≤ 300 * (n + 1 + ∑ v ∈ I, ch31Runs ctx L j p f ta v))
    (h₅ : k₅ ≤ 44 * (pieceGround74 ctx L p).card + 43) (hg : g ≤ convGlue37) :
    k₁ + k₂ + k₃ + k₄ + k₅ + g ≤ conv37Charge convCoef37 2 ctx L j p f I so ta :=
  (convCall37_phases_le h₁ h₂ h₃ h₄ h₅ hg).trans (convCall37_le_charge ctx L j p f I so ta)

end Call

section SE17

public theorem convCall37_se17 :
    (∀ n N Ls Lt : ℕ,
      convCallCost37 n N Ls Lt ≤ convCoef37 * (lg31 n + 1) ^ 2 * (1 + n + N + Ls + Lt)) ∧
    ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
      (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n)
      (c : ℕ), 2 ≤ c →
      convCallCost37 n (pieceGround74 ctx L p).card (∑ v ∈ I, ch31Runs ctx L j p f so v)
          (∑ v ∈ I, ch31Runs ctx L j p f ta v) ≤
        conv37Charge convCoef37 c ctx L j p f I so ta := by
  refine ⟨convCallCost37_le, fun ctx L j p f I so ta c hc ↦ ?_⟩
  refine (convCall37_le_charge ctx L j p f I so ta).trans ?_
  unfold conv37Charge
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hc))

theorem lt_lg31_pow (K : ℕ) : K < lg31 (2 ^ K) := by
  rw [lg31_eq_clog]
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (2 ^ K + 2)
  by_contra hc
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hc)
  omega

public theorem convCallCost37_not_log_one (K : ℕ) :
    ∃ n Ls : ℕ, K * (lg31 n + 1) * (1 + n + 0 + Ls + 0) < convCallCost37 n 0 Ls 0 := by
  refine ⟨2 ^ K, 2 ^ K + 1, ?_⟩
  have hK := lt_lg31_pow K
  unfold convCallCost37 convCore37
  generalize lg31 (2 ^ K) = l at *
  generalize 2 ^ K = n
  have hX : 0 < (l + 1) * (n + 1) := by positivity
  have hlt : 2 * K * ((l + 1) * (n + 1)) < 16400 * (l + 1) * ((l + 1) * (n + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith) hX
  have e1 : K * (l + 1) * (1 + n + 0 + (n + 1) + 0) = 2 * K * ((l + 1) * (n + 1)) := by ring
  have e2 : 16400 * (l + 1) * ((l + 1) * (n + 1)) ≤
      16400 * ((n + 1) + (l + 1) ^ 2 * (1 + (n + 1) + 0)) := by
    have : 16400 * (l + 1) * ((l + 1) * (n + 1)) = 16400 * ((l + 1) ^ 2 * (n + 1)) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (le_add_left (Nat.mul_le_mul_left _ (by omega)))
  rw [e1]
  omega

end SE17

section Wrap

@[expose] public def cgStar37 : ℕ := 2 * convCoef37 + 4000

public theorem cgStar37_eq : cgStar37 = 76200 := rfl

public theorem convCharge37_le_wrapCall {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    conv37Charge convCoef37 2 ctx L j p f I so ta ≤
      conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta := by
  unfold conv37Charge
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

public theorem conv37_wrap_instance (n : ℕ)
    {SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hQ : Q ≤ G) (hSR : SR ≤ SΛ)
    (hE1 : E1 ≤ SC) (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1)
    (hZ : Z ≤ (convCoef37 + 510) * Y)
    (hSE : SE ≤ (Q + 2 * convCoef37 + 370) * SR + 4000 * E1 + GF + D0 +
      (convCoef37 + 570 * (lg31 n + 1) + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * ((lg31 n + 1) * Y))
    (hM3 : M3 = (convCoef37 + 3400) * (lg31 n + 1) ^ 2 * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (cgStar37 * (lg31 n + 1) ^ 2 * (SΛ + SC) + cgStar37 * (lg31 n + 1) * (Y + BU) +
        G * SΛ + GF + (V + D1)) :=
  wrap37_arith_pow (e := 2) (c := cgStar37) (P := convCoef37) (l := lg31 n + 1) le_rfl
    (by omega) hQ hSR hE1 hV0 hCA hD hZ hSE hGl hM3

end Wrap

end BeyondImp037ConvCharge

#print axioms BeyondImp037ConvCharge.lg31_eq_clog
#print axioms BeyondImp037ConvCharge.conv37Cost_le_core
#print axioms BeyondImp037ConvCharge.convCall37_phases_le
#print axioms BeyondImp037ConvCharge.convCallCost37_le
#print axioms BeyondImp037ConvCharge.convCall37_le_charge
#print axioms BeyondImp037ConvCharge.convCall37Runs_le_charge
#print axioms BeyondImp037ConvCharge.convCall37_se17
#print axioms BeyondImp037ConvCharge.convCallCost37_not_log_one
#print axioms BeyondImp037ConvCharge.cgStar37_eq
#print axioms BeyondImp037ConvCharge.convCharge37_le_wrapCall
#print axioms BeyondImp037ConvCharge.conv37_wrap_instance
