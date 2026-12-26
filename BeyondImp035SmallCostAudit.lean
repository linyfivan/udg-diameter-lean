module

public import BeyondImp035SmallAudit

namespace BeyondImp035SmallCost

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035Small

public theorem pattern35_le {b Δ : ℕ} (hb1 : 1 ≤ b) (hbΔ : b < Δ) :
    (b * (4 * Δ + 1) + 1) ^ 4 ≤ 625 * Δ ^ 8 := by
  have base : b * (4 * Δ + 1) + 1 ≤ 5 * Δ ^ 2 := by nlinarith
  calc (b * (4 * Δ + 1) + 1) ^ 4 ≤ (5 * Δ ^ 2) ^ 4 := Nat.pow_le_pow_left base 4
    _ = 625 * Δ ^ 8 := by ring

public theorem smallPieceCost_le35 {c k b N ℓ π Δ : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hk : k < Δ ^ 2) (hbΔ : b < Δ) (hπ : π ≤ (b * (4 * Δ + 1) + 1) ^ 4) :
    smallPieceCost c k b N ℓ π ≤ c * (2 * Δ ^ 4 * k + b * N * ℓ + 625 * Δ ^ 9 * k) := by
  have hk2 : k ^ 2 ≤ Δ ^ 4 := by
    have := Nat.pow_le_pow_left hk.le 2
    rw [← pow_mul] at this
    simpa using this
  have h3 : k ^ 3 ≤ Δ ^ 4 * k := by
    calc k ^ 3 = k ^ 2 * k := by ring
      _ ≤ Δ ^ 4 * k := Nat.mul_le_mul_right k hk2
  have hkbk : k * b * k ≤ Δ ^ 4 * k :=
    calc k * b * k ≤ k * k * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left k hbk)
      _ = k ^ 3 := by ring
      _ ≤ Δ ^ 4 * k := h3
  have hπ' : π ≤ 625 * Δ ^ 8 := hπ.trans (pattern35_le hb1 hbΔ)
  have hkbπ : k * b * π ≤ 625 * Δ ^ 9 * k :=
    calc k * b * π ≤ k * Δ * (625 * Δ ^ 8) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left k hbΔ.le) hπ'
      _ = 625 * Δ ^ 9 * k := by ring
  unfold smallPieceCost
  calc c * k ^ 3 + c * b * N * ℓ + c * k * b * (π + k)
      = c * (k ^ 3 + b * N * ℓ + k * b * π + k * b * k) := by ring
    _ ≤ c * (Δ ^ 4 * k + b * N * ℓ + 625 * Δ ^ 9 * k + Δ ^ 4 * k) := by
        apply Nat.mul_le_mul_left
        omega
    _ = c * (2 * Δ ^ 4 * k + b * N * ℓ + 625 * Δ ^ 9 * k) := by ring

public theorem sum_smallPieceCost_le35 {n : ℕ} (L : StaticData74 n)
    (inj : Function.Injective L.bdAt)
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) {c ℓ Δ : ℕ}
    (π : Fin L.count → ℕ)
    (hπ : ∀ p, Small35 L Δ p → π p ≤ ((L.pieceBd p).card * (4 * Δ + 1) + 1) ^ 4) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
        smallPieceCost c (L.piece p).card (L.pieceBd p).card n ℓ (π p) ≤
      c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 9 * n) := by
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
          (c * (2 * Δ ^ 4 + 625 * Δ ^ 9) * (L.piece p).card +
            c * (n * ℓ) * (L.pieceBd p).card) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have small := (Finset.mem_filter.mp hp).2
        have pos : 1 ≤ (L.pieceBd p).card :=
          Finset.card_pos.mpr (L.pieceBd_nonempty rep_bd rep_mem p)
        obtain ⟨hk, hb⟩ := small
        rw [L.pieceBdCount_eq] at hb
        exact (smallPieceCost_le35 pos (L.card_pieceBd_le inj p) hk hb
          (hπ p ⟨hk, hb⟩)).trans (le_of_eq (by ring))
    _ ≤ ∑ p, (c * (2 * Δ ^ 4 + 625 * Δ ^ 9) * (L.piece p).card +
          c * (n * ℓ) * (L.pieceBd p).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = c * (2 * Δ ^ 4 + 625 * Δ ^ 9) * n + c * (n * ℓ) * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.sum_card_piece,
          L.sum_card_pieceBd]
    _ = c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 9 * n) := by ring

public theorem small35_cost_le {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) :
    ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) + 115 ≤
      10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 9 * n) +
        108 * n + 115 := by
  have hv := h.valid
  have cn := hv.count_le
  have hsum := sum_smallPieceCost_le35 L hv.bd_inj hv.rep_bd hv.rep_mem (c := 10000)
    (ℓ := Nat.clog 2 (n + 2)) (Δ := ctx.Δ) (smClassCount ctx L)
    (fun p _ ↦ smClassCount_le_vc h p)
  have e1 : ∀ p : Fin L.count, smStepCost35 ctx L p + 4 =
      (if Small35 L ctx.Δ p then smPieceCost ctx L p else 0) + 108 := fun p ↦ by
    unfold smStepCost35; omega
  rw [Finset.sum_congr rfl fun p _ ↦ e1 p, Finset.sum_add_distrib, ← Finset.sum_filter]
  have e2 : ∑ _p : Fin L.count, 108 = 108 * L.count := by simp [mul_comm]
  have le : ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceCost ctx L p ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smallPieceCost 10000 (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
          (smClassCount ctx L p) :=
    Finset.sum_le_sum fun p _ ↦ smPieceCost_le h p
  rw [e2]
  omega

public theorem small35_spec_bound {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hΔ : ctx.Δ ≤ n) (c208 : Holds m dir74Ans e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max e0 (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ 10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 9 * n) +
        108 * n + 115 :=
  MemSpec.mono (small35_spec h rdy hΔ c208 he) fun _ _ ⟨a, s, r, f, k⟩ ↦
    ⟨a, s, r, f, k.trans (small35_cost_le h)⟩

@[expose] public def pr35SmallStepsOf (d n : ℕ) : ℕ :=
  10000 * (628 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n)) + 108 * n + 115

public theorem pf35_small_bridge {n d B : ℕ} (hd : 0 < d)
    (hd10 : d ^ 10 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * d ^ 9 * n ≤
      628 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n) := by
  have hF : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  have hBle : B ≤ 24 * n * Nat.clog 2 (n + 2) / d := (Nat.le_div_iff_mul_le hd).mpr hb
  have hd9 : d ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2) / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [← pow_succ]; exact hd10)
  have hd49 : d ^ 4 ≤ d ^ 9 := Nat.pow_le_pow_right hd (by norm_num)
  have hnF : n ≤ bfsSteps74 1 n := by
    rw [hF]
    nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]
  have hnlF : n * Nat.clog 2 (n + 2) ≤ bfsSteps74 1 n := by
    rw [hF]
    exact Nat.mul_le_mul (by omega) (by omega)
  generalize 24 * n * Nat.clog 2 (n + 2) / d = Bh at hBle hd9 ⊢
  generalize bfsSteps74 1 n = F at hnF hnlF ⊢
  have t1 : d ^ 4 * n ≤ Bh * F := Nat.mul_le_mul (hd49.trans hd9) hnF
  have t2 : B * n * Nat.clog 2 (n + 2) ≤ Bh * F := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hBle hnlF
  have t3 : d ^ 9 * n ≤ Bh * F := Nat.mul_le_mul hd9 hnF
  have e : 2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * d ^ 9 * n =
      2 * (d ^ 4 * n) + B * n * Nat.clog 2 (n + 2) + 625 * (d ^ 9 * n) := by ring
  rw [e]
  generalize d ^ 4 * n = a at t1 ⊢
  generalize B * n * Nat.clog 2 (n + 2) = b at t2 ⊢
  generalize d ^ 9 * n = c at t3 ⊢
  generalize Bh * F = X at t1 t2 t3 ⊢
  omega

public theorem pf35_small_cost_le {n d B : ℕ} (hd : 0 < d)
    (hd10 : d ^ 10 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    10000 * (2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * d ^ 9 * n) + 108 * n + 115 ≤
      pr35SmallStepsOf d n := by
  have br := pf35_small_bridge hd hd10 hb
  unfold pr35SmallStepsOf
  omega

public theorem small35_spec_steps {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hΔ : ctx.Δ ≤ n) (hd : 0 < ctx.Δ) (hd10 : ctx.Δ ^ 10 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧ c ≤ pr35SmallStepsOf ctx.Δ n :=
  MemSpec.mono (small35_spec_E h rdy hΔ c208) fun _ _ ⟨a, s, r, f, k⟩ ↦
    ⟨a, s, r, f, (k.trans (small35_cost_le h)).trans (pf35_small_cost_le hd hd10 hB)⟩

end BeyondImp035SmallCost

#print axioms BeyondImp035SmallCost.pattern35_le
#print axioms BeyondImp035SmallCost.smallPieceCost_le35
#print axioms BeyondImp035SmallCost.sum_smallPieceCost_le35
#print axioms BeyondImp035SmallCost.small35_cost_le
#print axioms BeyondImp035SmallCost.small35_spec_bound
#print axioms BeyondImp035SmallCost.pf35_small_bridge
#print axioms BeyondImp035SmallCost.pf35_small_cost_le
#print axioms BeyondImp035SmallCost.small35_spec_steps
