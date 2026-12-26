module

public import BeyondImp033BridgeAudit
public import BeyondImp033LayoutAudit
public import Imp13AsymptoticAudit
public import BeyondImp035ExpectAudit

set_option linter.unusedSectionVars false

namespace BeyondImp035Bridge

open Finset BaselineAudit ImproveAudit BeyondImp033Expect BeyondImp033Bridge BeyondImp033Layout
  BeyondImp035Expect

public theorem runs33_expect_full {n : ℕ} (ctx : Section74Context n) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, (runs33 ctx j u : ℝ)) ≤
      4 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 12 + (n : ℝ) ^ 2 * (L + 1)) := by
  refine le_trans ?_ (runs35full ctx hn hD hm hK hL hL')
  have hD0 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hD0
  unfold ImproveAudit.uavg
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact sum_le_sum fun u _ => sum_le_sum fun j _ => runs33_le_roundRuns33 ctx j u

section Runs

variable {n : ℕ}

@[expose] public noncomputable def runsBound35 (σ n Δ : ℕ) : ℝ :=
  4 * 10 ^ 18 * (σ + 1) * Real.log ((n : ℝ) + 2) *
    ((n : ℝ) * ((Δ : ℝ) + 1) ^ 11 + (n : ℝ) ^ 2 * ((Nat.log 2 (Δ ^ 2) : ℝ) + 1) / ((Δ : ℝ) + 1))

public theorem runsBound35_nonneg (σ n Δ : ℕ) : 0 ≤ runsBound35 σ n Δ := by
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h : 0 ≤ (n : ℝ) * ((Δ : ℝ) + 1) ^ 11 +
      (n : ℝ) ^ 2 * ((Nat.log 2 (Δ ^ 2) : ℝ) + 1) / ((Δ : ℝ) + 1) := by positivity
  unfold runsBound35
  exact mul_nonneg (mul_nonneg (by positivity) hl) h

public theorem uavg_activeRuns35_le (ctx : Section74Context n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) : ℕ) : ℝ)) ≤
      runsBound35 ctx.σ n ctx.Δ := by
  have hK0 : ctx.Δ ^ 2 ≠ 0 := by positivity
  have key := runs33_expect_full ctx (K := ctx.Δ ^ 2) (m := ctx.activeRounds) (D := ctx.Δ)
    (L := Nat.log 2 (ctx.Δ ^ 2)) hn hΔ (by have := ctx.rounds_spec.2.2.2.1; omega) rfl
    (Nat.pow_log_le_self 2 hK0) (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hmono : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) : ℕ) : ℝ)) ≤
      uavg (fun u : Fin (ctx.Δ ^ 2) → Fin n ↦
        ∑ j : Fin ctx.activeRounds, (runs33 ctx j u : ℝ)) := by
    refine uavg_mono fun u ↦ ?_
    have h := as31_sum_ite_le_range ctx.rounds ctx.activeRounds (fun i ↦ runs33 ctx i u)
    beta_reduce at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact_mod_cast h
  have hD : (0 : ℝ) < (ctx.Δ : ℝ) + 1 := by positivity
  refine hmono.trans ?_
  rw [← mul_le_mul_iff_of_pos_left hD]
  refine key.trans (le_of_eq ?_)
  unfold runsBound35
  field_simp

end Runs

end BeyondImp035Bridge

#print axioms BeyondImp035Bridge.runs33_expect_full
#print axioms BeyondImp035Bridge.runsBound35_nonneg
#print axioms BeyondImp035Bridge.uavg_activeRuns35_le
