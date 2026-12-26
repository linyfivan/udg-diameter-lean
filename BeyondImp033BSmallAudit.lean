module

public import Small74LoopAudit

namespace BaselineAudit
open UDG.Ram

public theorem smallPieceCost_le_bd {c P m N ℓ π Δ : ℕ} (hm1 : 1 ≤ m) (hmP : m ≤ P)
    (hP : P < Δ ^ 2) (hπ : π ≤ (m * (4 * Δ + 1) + 1) ^ 4) :
    smallPieceCost c P m N ℓ π ≤ c * (2 * Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * m) := by
  have hP2 : P ^ 2 ≤ Δ ^ 4 := by
    have := Nat.pow_le_pow_left hP.le 2
    rw [← pow_mul] at this
    simpa using this
  have h3 : P ^ 3 ≤ Δ ^ 4 * P := by
    have := Nat.mul_le_mul_right P hP2
    calc P ^ 3 = P ^ 2 * P := by ring
      _ ≤ Δ ^ 4 * P := this
  have hPmP : P * m * P ≤ Δ ^ 4 * P := by
    have : P * m * P ≤ P * P * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left P hmP)
    calc P * m * P ≤ P * P * P := this
      _ = P ^ 3 := by ring
      _ ≤ Δ ^ 4 * P := h3
  have base : m * (4 * Δ + 1) + 1 ≤ 5 * m * Δ := by nlinarith
  have hπ' : π ≤ 625 * m ^ 4 * Δ ^ 4 :=
    hπ.trans ((Nat.pow_le_pow_left base 4).trans (le_of_eq (by ring)))
  have hPm4 : P * m ^ 4 ≤ Δ ^ 10 := by
    have h1 : P ≤ Δ ^ 2 := hP.le
    have h2 : m ^ 4 ≤ Δ ^ 8 := by
      have := Nat.pow_le_pow_left (hmP.trans hP.le) 4
      rw [← pow_mul] at this
      simpa using this
    calc P * m ^ 4 ≤ Δ ^ 2 * Δ ^ 8 := Nat.mul_le_mul h1 h2
      _ = Δ ^ 10 := by ring
  have hPmπ : P * m * π ≤ 625 * Δ ^ 14 * m := by
    calc P * m * π ≤ P * m * (625 * m ^ 4 * Δ ^ 4) := Nat.mul_le_mul_left _ hπ'
      _ = 625 * Δ ^ 4 * m * (P * m ^ 4) := by ring
      _ ≤ 625 * Δ ^ 4 * m * Δ ^ 10 := Nat.mul_le_mul_left _ hPm4
      _ = 625 * Δ ^ 14 * m := by ring
  unfold smallPieceCost
  calc c * P ^ 3 + c * m * N * ℓ + c * P * m * (π + P)
      = c * (P ^ 3 + m * N * ℓ + P * m * π + P * m * P) := by ring
    _ ≤ c * (Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * m + Δ ^ 4 * P) := by
        apply Nat.mul_le_mul_left
        omega
    _ = c * (2 * Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * m) := by ring

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem sum_smallPieceCost_le_bd (inj : Function.Injective L.bdAt)
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) {c ℓ Δ : ℕ}
    (π : Fin L.count → ℕ)
    (hπ : ∀ p, ¬ Δ ^ 2 ≤ (L.piece p).card →
      π p ≤ ((L.pieceBd p).card * (4 * Δ + 1) + 1) ^ 4) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card),
        smallPieceCost c (L.piece p).card (L.pieceBd p).card n ℓ (π p) ≤
      c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 14 * L.B) := by
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card),
          (c * (2 * Δ ^ 4) * (L.piece p).card +
            c * (n * ℓ + 625 * Δ ^ 14) * (L.pieceBd p).card) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have small := (Finset.mem_filter.mp hp).2
        have pos : 1 ≤ (L.pieceBd p).card :=
          Finset.card_pos.mpr (L.pieceBd_nonempty rep_bd rep_mem p)
        exact (smallPieceCost_le_bd pos (L.card_pieceBd_le inj p) (lt_of_not_ge small)
          (hπ p small)).trans (le_of_eq (by ring))
    _ ≤ ∑ p, (c * (2 * Δ ^ 4) * (L.piece p).card +
          c * (n * ℓ + 625 * Δ ^ 14) * (L.pieceBd p).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = c * (2 * Δ ^ 4) * n + c * (n * ℓ + 625 * Δ ^ 14) * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.sum_card_piece,
          L.sum_card_pieceBd]
    _ = c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 14 * L.B) := by ring

end StaticData74

public theorem small74_cost_le_bd {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) :
    ∑ p : Fin L.count, (smStepCost ctx L p + 4) + 115 ≤
      10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 14 * L.B) +
        64 * n + 115 := by
  have hv := h.valid
  have hsum := L.sum_smallPieceCost_le_bd hv.bd_inj hv.rep_bd hv.rep_mem (c := 10000)
    (ℓ := Nat.clog 2 (n + 2)) (Δ := ctx.Δ) (smClassCount ctx L)
    (fun p _ ↦ smClassCount_le_vc h p)
  have e1 : ∀ p : Fin L.count, smStepCost ctx L p + 4 =
      (if ¬ ctx.Δ ^ 2 ≤ (L.piece p).card then smPieceCost ctx L p else 0) + 64 := fun p ↦ by
    unfold smStepCost; omega
  rw [Finset.sum_congr rfl fun p _ ↦ e1 p, Finset.sum_add_distrib, ← Finset.sum_filter]
  have e2 : ∑ _p : Fin L.count, 64 = 64 * L.count := by simp [mul_comm]
  have cn := hv.count_le
  have le : ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ ctx.Δ ^ 2 ≤ (L.piece p).card),
        smPieceCost ctx L p ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ ctx.Δ ^ 2 ≤ (L.piece p).card),
        smallPieceCost 10000 (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
          (smClassCount ctx L p) :=
    Finset.sum_le_sum fun p _ ↦ smPieceCost_le h p
  rw [e2]
  omega

public theorem small_bd_term_le {n B Δ ℓ : ℕ} (hB : B * Δ ≤ 24 * n * ℓ) :
    625 * Δ ^ 14 * B ≤ 15000 * n * ℓ * Δ ^ 13 := by
  calc 625 * Δ ^ 14 * B = 625 * Δ ^ 13 * (B * Δ) := by ring
    _ ≤ 625 * Δ ^ 13 * (24 * n * ℓ) := Nat.mul_le_mul_left _ hB
    _ = 15000 * n * ℓ * Δ ^ 13 := by ring

end BaselineAudit

#print axioms BaselineAudit.smallPieceCost_le_bd
#print axioms BaselineAudit.StaticData74.sum_smallPieceCost_le_bd
#print axioms BaselineAudit.small74_cost_le_bd
#print axioms BaselineAudit.small_bd_term_le
