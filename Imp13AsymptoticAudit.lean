module

public import Imp13RoundSpecAudit
public import Imp13SetupAudit
public import Expect74AsymptoticAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory
open scoped ENNReal

section Factors

variable {n : ℕ}

public theorem as31_lg_le (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ 6 * (Real.log n + 1) := by
  have h := p31_clog_le hn
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  linarith

public theorem as31_T_le (cB : ℕ) (hn : 1 ≤ n) :
    (bfsSteps74 cB n : ℝ) + n + 1 ≤ 2 * (6 * cB + 1) * n * (Real.log n + 1) := by
  have hl := as31_lg_le hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have L1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have e : (bfsSteps74 cB n : ℝ) = cB * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) := by
    unfold bfsSteps74; push_cast; ring
  rw [e]
  have h2 : (cB : ℝ) * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ≤
      cB * (2 * n) * (6 * (Real.log n + 1)) := by
    gcongr
    linarith
  have h3 : (n : ℝ) * 1 ≤ n * (Real.log n + 1) :=
    mul_le_mul_of_nonneg_left L1 (by linarith)
  linarith

public theorem as31_viewsUnit_le (cB cg : ℕ) (hn : 1 ≤ n) :
    (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) ≤
      12 * cg * (6 * cB + 1) * n * (Real.log n + 1) ^ 2 := by
  have hl := as31_lg_le hn
  have hT := as31_T_le cB hn
  have e : (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) =
      cg * ((Nat.clog 2 (n + 2) : ℝ) + 1) * ((bfsSteps74 cB n : ℝ) + n + 1) := by
    unfold viewsUnit31; push_cast; ring
  rw [e]
  calc (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) * ((bfsSteps74 cB n : ℝ) + n + 1)
      ≤ cg * (6 * (Real.log n + 1)) * (2 * (6 * cB + 1) * n * (Real.log n + 1)) := by
        gcongr
    _ = _ := by ring

public theorem as31_one_le_P (hn : 1 ≤ n) {ε' : ℝ} (hε' : 0 ≤ ε') : 1 ≤ (n : ℝ) ^ ε' :=
  Real.one_le_rpow (by exact_mod_cast hn) hε'

public theorem as31_Qg_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (cU : ℕ)
    (hP : 1 ≤ (n : ℝ) ^ ε') :
    ((queryConsts74 T C C1 ε' n cU).Qg : ℝ) ≤ (C + 201) * (n : ℝ) ^ ε' := by
  show (⌈C * (n : ℝ) ^ ε' + 200⌉₊ : ℝ) ≤ _
  have h := Nat.ceil_lt_add_one (show 0 ≤ C * (n : ℝ) ^ ε' + 200 by positivity)
  linarith

public theorem as31_Ag_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC1 : 0 ≤ C1) (cU : ℕ) (hn : 1 ≤ n)
    (hP : 1 ≤ (n : ℝ) ^ ε') :
    ((queryConsts74 T C C1 ε' n cU).Ag : ℝ) ≤
      (25 * C1 + 200000) * ((n : ℝ) ^ ε' * (Real.log n + 1)) := by
  show (⌈25 * q5RecSlope C1 ε' n⌉₊ : ℝ) ≤ _
  have hs : q5RecSlope C1 ε' n =
      C1 * (n : ℝ) ^ ε' + 458 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 529 := rfl
  have nn : 0 ≤ 25 * q5RecSlope C1 ε' n := by rw [hs]; positivity
  have h := Nat.ceil_lt_add_one nn
  rw [hs] at h ⊢
  have hl := p31_clog_le hn
  have Λ1 : 1 ≤ Real.log n + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  have p1 : P ≤ P * Λ := le_mul_of_one_le_right (by linarith) Λ1
  have p2 : Λ ≤ P * Λ := le_mul_of_one_le_left (by linarith) hP
  have c1 : C1 * P ≤ C1 * (P * Λ) := mul_le_mul_of_nonneg_left p1 hC1
  linarith

public theorem as31_Kg_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC1 : 0 ≤ C1) (cU : ℕ) (hn : 1 ≤ n)
    (hP : 1 ≤ (n : ℝ) ^ ε') :
    ((queryConsts74 T C C1 ε' n cU).Kg : ℝ) ≤
      (25 * C1 + 310000) * ((n : ℝ) ^ ε' * (Real.log n + 1)) := by
  show (⌈25 * q5RecConst C1 ε' n + 2953⌉₊ : ℝ) ≤ _
  have hs : q5RecConst C1 ε' n =
      C1 * (n : ℝ) ^ ε' + 687 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 1095 := rfl
  have nn : 0 ≤ 25 * q5RecConst C1 ε' n + 2953 := by rw [hs]; positivity
  have h := Nat.ceil_lt_add_one nn
  rw [hs] at h ⊢
  have hl := p31_clog_le hn
  have Λ1 : 1 ≤ Real.log n + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  have p1 : P ≤ P * Λ := le_mul_of_one_le_right (by linarith) Λ1
  have p2 : Λ ≤ P * Λ := le_mul_of_one_le_left (by linarith) hP
  have c1 : C1 * P ≤ C1 * (P * Λ) := mul_le_mul_of_nonneg_left p1 hC1
  linarith

public theorem as31_c5_le (T : ℕ → ℕ) (C C1 ε' : ℝ) (cU : ℕ) (hn : 1 ≤ n) :
    ((queryConsts74 T C C1 ε' n cU).c5 : ℝ) ≤ 167 * (Real.log n + 1) := by
  have h : ((queryConsts74 T C C1 ε' n cU).c5 : ℝ) ≤ 8 * (Nat.clog 2 (n + 2) : ℝ) + 127 := by
    exact_mod_cast ea74_c5_le T C C1 ε' n cU
  have hl := p31_clog_le hn
  have Λ1 : 1 ≤ Real.log n + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  linarith

@[expose] public noncomputable def as31CoefC (C C1 : ℝ) (cU cg : ℕ) : ℝ :=
  6 * cg + C + 25 * C1 + 200201 + cU

public theorem as31_coef_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ)
    (hn : 1 ≤ n) (hε' : 0 ≤ ε') :
    (round31Coef (queryConsts74 T C C1 ε' n cU) cg n : ℝ) ≤
      as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1)) := by
  have hP := as31_one_le_P hn hε'
  have hQ := as31_Qg_le T hC cU (C1 := C1) hP
  have hA := as31_Ag_le T (C := C) hC1 cU hn hP
  have hl := as31_lg_le hn
  have e : (round31Coef (queryConsts74 T C C1 ε' n cU) cg n : ℝ) =
      cg * ((Nat.clog 2 (n + 2) : ℝ) + 1) + ((queryConsts74 T C C1 ε' n cU).Qg : ℝ) +
        ((queryConsts74 T C C1 ε' n cU).Ag : ℝ) + cU := by
    have hcU : (queryConsts74 T C C1 ε' n cU).cU = cU := rfl
    unfold round31Coef lg31; push_cast; rw [hcU]; ring
  rw [e]
  have Λ1 : 1 ≤ Real.log n + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  have p1 : P ≤ P * Λ := le_mul_of_one_le_right (by linarith) Λ1
  have p2 : Λ ≤ P * Λ := le_mul_of_one_le_left (by linarith) hP
  have p3 : 1 ≤ P * Λ := by linarith
  have g1 : (cg : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ≤ cg * (6 * (P * Λ)) := by
    gcongr; linarith
  have g2 : (C + 201) * P ≤ (C + 201) * (P * Λ) := mul_le_mul_of_nonneg_left p1 (by linarith)
  have g3 : (cU : ℝ) ≤ cU * (P * Λ) := le_mul_of_one_le_right (by positivity) p3
  unfold as31CoefC
  linarith

end Factors

section Counting

variable {n : ℕ}

public theorem as31_card_filter_lt_le (r A : ℕ) :
    (univ.filter fun j : Fin r => (j : ℕ) < A).card ≤ A := by
  calc (univ.filter fun j : Fin r => (j : ℕ) < A).card
      = ((univ.filter fun j : Fin r => (j : ℕ) < A).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (range A).card := card_le_card (by
        intro x hx
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact mem_range.mpr ha)
    _ = A := card_range A

public theorem as31_sum_ite_const_le (r A c : ℕ) :
    ∑ j : Fin r, (if (j : ℕ) < A then c else 0) ≤ A * c := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (as31_card_filter_lt_le r A)

public theorem as31_sum_ite_le_range (r A : ℕ) (f : ℕ → ℕ) :
    ∑ j : Fin r, (if (j : ℕ) < A then f j else 0) ≤ ∑ i ∈ range A, f i := by
  rw [← sum_filter]
  calc ∑ j ∈ univ.filter (fun j : Fin r => (j : ℕ) < A), f j
      = ∑ i ∈ (univ.filter fun j : Fin r => (j : ℕ) < A).map Fin.valEmbedding, f i := by
        rw [sum_map]; rfl
    _ ≤ ∑ i ∈ range A, f i := sum_le_sum_of_subset (by
        intro x hx
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact mem_range.mpr ha)

public theorem as31_sum_piece_card_le (L : StaticData74 n) (S : Finset (Fin L.count)) :
    ∑ P ∈ S, (L.piece P).card ≤ n := by
  rw [← card_biUnion]
  · exact (card_le_univ _).trans (by simp)
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x ha hb
    exact hab ((L.mem_piece.mp ha).symm.trans (L.mem_piece.mp hb))

public theorem as31_pieceGrpCount_le (L : StaticData74 n) (P : Fin L.count) :
    L.pieceGrpCount P ≤ (L.piece P).card := by
  calc L.pieceGrpCount P ≤ ((L.piece P).image L.grpOf).card := by
        unfold StaticData74.pieceGrpCount
        apply card_le_card
        intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg
        obtain ⟨v, hv, hp⟩ := hg
        exact mem_image.mpr ⟨v, L.mem_piece.mpr hp, hv⟩
    _ ≤ (L.piece P).card := card_image_le

public theorem as31_geoFix_le (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) :
    geoFix31 K ctx L ≤ ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg +
      (largePieces74 ctx L).card * K.c5) := by
  unfold geoFix31
  apply Nat.mul_le_mul_left
  have e : ∑ P ∈ largePieces74 ctx L, ((25 * K.Qg + 7000 + K.cU) * (L.piece P).card +
      L.pieceGrpCount P * K.Kg + K.c5) =
      (25 * K.Qg + 7000 + K.cU) * ∑ P ∈ largePieces74 ctx L, (L.piece P).card +
        (∑ P ∈ largePieces74 ctx L, L.pieceGrpCount P) * K.Kg +
        (largePieces74 ctx L).card * K.c5 := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum, sum_mul, sum_const, smul_eq_mul]
  rw [e]
  have h1 := as31_sum_piece_card_le L (largePieces74 ctx L)
  have h2 : ∑ P ∈ largePieces74 ctx L, L.pieceGrpCount P ≤ n :=
    (sum_le_sum fun P _ => as31_pieceGrpCount_le L P).trans h1
  have h3 := Nat.mul_le_mul_left (25 * K.Qg + 7000 + K.cU) h1
  have h4 := Nat.mul_le_mul_right K.Kg h2
  omega

public theorem as31_bdUpdates_eq (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) : bdUpdates31 ctx L j = layerCountUniv ctx L j := rfl

public theorem as31_sum_bdUpdates_le (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then bdUpdates31 ctx L j else 0) ≤
      n * L.bd.card := by
  calc ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then bdUpdates31 ctx L j else 0)
      = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          layerCountUniv ctx L (j : ℕ) else 0) := rfl
    _ ≤ ∑ i ∈ range ctx.activeRounds, layerCountUniv ctx L i :=
        as31_sum_ite_le_range _ _ (fun i => layerCountUniv ctx L i)
    _ ≤ n * L.bd.card := (sum_layerCountUniv_le_boundary ctx L _).2

public theorem as31_round31Det_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) :
    round31Det K cg ctx L j =
      (cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)) +
        geoFix31 K ctx L + cg * (ctx.σ + 1)) + cg * (lg31 n + 1) * bdUpdates31 ctx L j := by
  unfold round31Det; ring

public theorem as31_sumDet_le_nat (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round31Det K cg ctx L j else 0) ≤
      ctx.activeRounds * (cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) *
          ((largePieces74 ctx L).card + 1)) + geoFix31 K ctx L + cg * (ctx.σ + 1)) +
        cg * (lg31 n + 1) * (n * L.bd.card) := by
  set c0 := cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)) +
    geoFix31 K ctx L + cg * (ctx.σ + 1)
  set m := cg * (lg31 n + 1)
  have e : ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round31Det K cg ctx L j
      else 0) = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then c0 else 0) +
        m * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then bdUpdates31 ctx L j
          else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · exact as31_round31Det_eq K cg ctx L j
    · simp
  rw [e]
  exact Nat.add_le_add (as31_sum_ite_const_le _ _ _)
    (Nat.mul_le_mul_left _ (as31_sum_bdUpdates_le ctx L))

end Counting

section Det

variable {n : ℕ}

public theorem as31_param_facts (hn : 1 ≤ n) :
    (1 : ℝ) ≤ p31Delta n ∧ (1 : ℝ) ≤ p31Rho n ∧
      (p31Delta n : ℝ) * n ≤ 8 * (n : ℝ) ^ ((31 : ℝ) / 16) ∧
      (p31Delta n : ℝ) ≤ 8 * (n : ℝ) ^ ((31 : ℝ) / 16) ∧
      (n : ℝ) ^ 2 / p31Delta n ≤ (n : ℝ) ^ ((31 : ℝ) / 16) ∧
      1 ≤ (n : ℝ) ^ ((31 : ℝ) / 16) := by
  obtain ⟨t1, t2, -, -, -, -, -, -⟩ := p31_terms_le hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have D1 : (1 : ℝ) ≤ p31Delta n := by exact_mod_cast p31Delta_pos hn
  have ρ1 : (1 : ℝ) ≤ p31Rho n := by exact_mod_cast p31Rho_pos hn
  have hDn : (p31Delta n : ℝ) * n ≤ 8 * (n : ℝ) ^ ((31 : ℝ) / 16) := by
    have : (p31Delta n : ℝ) * n * 1 ≤ (p31Delta n : ℝ) * n * p31Rho n :=
      mul_le_mul_of_nonneg_left ρ1 (by positivity)
    linarith
  have hD : (p31Delta n : ℝ) ≤ 8 * (n : ℝ) ^ ((31 : ℝ) / 16) := by
    have : (p31Delta n : ℝ) * 1 ≤ (p31Delta n : ℝ) * n :=
      mul_le_mul_of_nonneg_left x1 (by positivity)
    linarith
  exact ⟨D1, ρ1, hDn, hD, t1, Real.one_le_rpow x1 (by norm_num)⟩

public theorem as31_large_le (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : ctx.Δ = p31Delta n) :
    (ctx.activeRounds : ℝ) * ((n : ℝ) + 1) * ((largePieces74 ctx L).card + 1) ≤
      90 * (n : ℝ) ^ ((31 : ℝ) / 16) := by
  obtain ⟨D1, -, hDn, -, t1, -⟩ := as31_param_facts hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * p31Delta n := by
    have := ctx.rounds_spec.2.2.2.1; rw [hΔ] at this; exact_mod_cast this
  have hL : ((largePieces74 ctx L).card : ℝ) * (p31Delta n : ℝ) ^ 2 ≤ n := by
    have := largePieces74_card_mul_le ctx L; rw [hΔ] at this; exact_mod_cast this
  set D := (p31Delta n : ℝ)
  set N := (n : ℝ)
  set Lc := ((largePieces74 ctx L).card : ℝ)
  have Lc0 : 0 ≤ Lc := Nat.cast_nonneg _
  have hNDL : N * D * Lc ≤ N ^ 2 / D := by
    rw [le_div_iff₀ (by linarith)]
    calc N * D * Lc * D = N * (Lc * D ^ 2) := by ring
      _ ≤ N * N := mul_le_mul_of_nonneg_left hL (by linarith)
      _ = N ^ 2 := by ring
  calc (ctx.activeRounds : ℝ) * (N + 1) * (Lc + 1) ≤ (5 * D) * (2 * N) * (Lc + 1) := by
        gcongr; linarith
    _ = 10 * (N * D * Lc) + 10 * (D * N) := by ring
    _ ≤ 90 * (n : ℝ) ^ ((31 : ℝ) / 16) := by linarith

@[expose] public noncomputable def as31DetC (C C1 : ℝ) (cU cg : ℕ) : ℝ :=
  22180 * cg + 1440 * (25 * C + 25 * C1 + cU + 322192)

public theorem as31_sumDet_le (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (cU cg : ℕ) (hε' : 0 ≤ ε') (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hσ : ctx.σ = 36) (hΔ : ctx.Δ = p31Delta n)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round31Det (queryConsts74 T C C1 ε' n cU) cg ctx L j else 0) : ℕ) : ℝ) ≤
      as31DetC C C1 cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 2 * (n : ℝ) ^ ((31 : ℝ) / 16)) := by
  set K := queryConsts74 T C C1 ε' n cU with hK
  have hnat := as31_sumDet_le_nat K cg ctx L
  have hgeo := as31_geoFix_le K ctx L
  rw [hσ] at hnat hgeo
  have hgeoR : (geoFix31 K ctx L : ℝ) ≤ 36 * ((25 * (K.Qg : ℝ) + 7000 + K.cU) * n + n * K.Kg +
      ((largePieces74 ctx L).card : ℝ) * K.c5) := by exact_mod_cast hgeo
  refine le_trans ((Nat.cast_le (α := ℝ)).mpr hnat) ?_
  try simp only [lg31]
  push_cast
  obtain ⟨D1, -, hDn, hD, -, W1⟩ := as31_param_facts hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hP := as31_one_le_P hn hε'
  have hl := as31_lg_le hn
  have hQ := as31_Qg_le T hC cU (C1 := C1) hP
  have hKg := as31_Kg_le T (C := C) hC1 cU hn hP
  have hc5 := as31_c5_le T C C1 ε' cU hn
  have hlarge := as31_large_le hn ctx L hΔ
  have hbd := p31_bdTerm_le L hn (by rw [← hΔ]; exact hB)
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * p31Delta n := by
    have := ctx.rounds_spec.2.2.2.1; rw [hΔ] at this; exact_mod_cast this
  have hLn : ((largePieces74 ctx L).card : ℝ) ≤ n := by
    have h1 := largePieces74_card_mul_le ctx L
    have h2 : 1 ≤ ctx.Δ ^ 2 := Nat.one_le_pow _ _ (by rw [hΔ]; exact p31Delta_pos hn)
    have : (largePieces74 ctx L).card ≤ n :=
      (Nat.le_mul_of_pos_right _ h2).trans h1
    exact_mod_cast this

  set W := (n : ℝ) ^ ((31 : ℝ) / 16)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set D := (p31Delta n : ℝ)
  set N := (n : ℝ)
  set A := (ctx.activeRounds : ℝ)
  set Lc := ((largePieces74 ctx L).card : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set G := (geoFix31 K ctx L : ℝ)
  set bd := (L.bd.card : ℝ)
  set H := 25 * C + 25 * C1 + (cU : ℝ) + 322192 with hH
  have W0 : 0 ≤ W := by linarith
  have A0 : 0 ≤ A := Nat.cast_nonneg _
  have N0 : 0 ≤ N := by linarith
  have bd0 : 0 ≤ bd := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have cg0 : (0 : ℝ) ≤ cg := Nat.cast_nonneg _
  have PΛ1 : P ≤ P * Λ := le_mul_of_one_le_right (by linarith) Λ1
  have PΛ2 : Λ ≤ P * Λ := le_mul_of_one_le_left (by linarith) hP
  have PΛ3 : 1 ≤ P * Λ := by linarith

  have hQg0 : (0 : ℝ) ≤ (K.Qg : ℝ) := Nat.cast_nonneg _
  have hcU : (K.cU : ℝ) = cU := rfl
  have hbr : 25 * (K.Qg : ℝ) + 7000 + K.cU + K.Kg + K.c5 ≤ H * (P * Λ) := by
    rw [hcU, hH]
    have g1 : (C + 201) * P ≤ (C + 201) * (P * Λ) := mul_le_mul_of_nonneg_left PΛ1 (by linarith)
    have g2 : (cU : ℝ) ≤ cU * (P * Λ) := le_mul_of_one_le_right (by positivity) PΛ3
    linarith
  have hG : G ≤ 36 * N * (H * (P * Λ)) := by
    have c5le : Lc * (K.c5 : ℝ) ≤ N * K.c5 :=
      mul_le_mul_of_nonneg_right hLn (Nat.cast_nonneg _)
    have : G ≤ 36 * (N * (25 * (K.Qg : ℝ) + 7000 + K.cU + K.Kg + K.c5)) := by
      have e : N * (25 * (K.Qg : ℝ) + 7000 + K.cU + K.Kg + K.c5) =
          (25 * (K.Qg : ℝ) + 7000 + K.cU) * N + N * K.Kg + N * K.c5 := by ring
      rw [e]; linarith
    have : N * (25 * (K.Qg : ℝ) + 7000 + K.cU + K.Kg + K.c5) ≤ N * (H * (P * Λ)) :=
      mul_le_mul_of_nonneg_left hbr N0
    linarith

  have T1 : A * (cg * (ℓ + 1) * ((36 + 1) * (N + 1) * (Lc + 1))) ≤ 19980 * cg * (Λ * W) := by
    have e : A * (cg * (ℓ + 1) * ((36 + 1) * (N + 1) * (Lc + 1))) =
        37 * cg * (ℓ + 1) * (A * (N + 1) * (Lc + 1)) := by ring
    rw [e]
    have : 37 * cg * (ℓ + 1) * (A * (N + 1) * (Lc + 1)) ≤ 37 * cg * (6 * Λ) * (90 * W) := by
      gcongr
    linarith
  have T2 : cg * (ℓ + 1) * (N * bd) ≤ 720 * cg * (Λ ^ 2 * W) := by
    have hnb : N * bd ≤ 120 * W * Λ := by linarith
    calc cg * (ℓ + 1) * (N * bd) ≤ cg * (6 * Λ) * (120 * W * Λ) := by gcongr
      _ = 720 * cg * (Λ ^ 2 * W) := by ring
  have T3 : A * G ≤ 1440 * H * (P * Λ * W) := by
    have H0 : 0 ≤ H := by rw [hH]; positivity
    calc A * G ≤ (5 * D) * (36 * N * (H * (P * Λ))) := by
          apply mul_le_mul hA hG (by positivity) (by positivity)
      _ = 180 * H * (P * Λ) * (D * N) := by ring
      _ ≤ 180 * H * (P * Λ) * (8 * W) := by
          apply mul_le_mul_of_nonneg_left hDn; positivity
      _ = 1440 * H * (P * Λ * W) := by ring
  have T4 : A * (cg * (36 + 1)) ≤ 1480 * cg * W := by
    calc A * (cg * (36 + 1)) ≤ (5 * D) * (cg * (36 + 1)) := by gcongr
      _ = 185 * cg * D := by ring
      _ ≤ 185 * cg * (8 * W) := by gcongr
      _ = 1480 * cg * W := by ring

  have m1 : Λ * W ≤ P * Λ ^ 2 * W := by
    have : Λ ≤ P * Λ ^ 2 := (le_self_pow₀ Λ1 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hP)
    exact mul_le_mul_of_nonneg_right this W0
  have m2 : Λ ^ 2 * W ≤ P * Λ ^ 2 * W := by
    have : Λ ^ 2 ≤ P * Λ ^ 2 := le_mul_of_one_le_left (by positivity) hP
    exact mul_le_mul_of_nonneg_right this W0
  have m3 : P * Λ * W ≤ P * Λ ^ 2 * W := by
    have : P * Λ ≤ P * Λ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ Λ1 (by norm_num)) (by linarith)
    exact mul_le_mul_of_nonneg_right this W0
  have m4 : W ≤ P * Λ ^ 2 * W := by
    have : 1 ≤ P * Λ ^ 2 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ Λ1)
    exact le_mul_of_one_le_left W0 this
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have k1 := mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 19980 * cg)
  have k2 := mul_le_mul_of_nonneg_left m2 (by positivity : (0 : ℝ) ≤ 720 * cg)
  have k3 := mul_le_mul_of_nonneg_left m3 (by positivity : (0 : ℝ) ≤ 1440 * H)
  have k4 := mul_le_mul_of_nonneg_left m4 (by positivity : (0 : ℝ) ≤ 1480 * cg)
  have hfin : as31DetC C C1 cU cg * (P * Λ ^ 2 * W) =
      19980 * cg * (P * Λ ^ 2 * W) + 720 * cg * (P * Λ ^ 2 * W) +
        1440 * H * (P * Λ ^ 2 * W) + 1480 * cg * (P * Λ ^ 2 * W) := by
    unfold as31DetC; rw [hH]; ring
  rw [hfin]
  calc _ = A * (cg * (ℓ + 1) * ((36 + 1) * (N + 1) * (Lc + 1))) + A * G + A * (cg * (36 + 1)) +
        cg * (ℓ + 1) * (N * bd) := by ring
    _ ≤ _ := by linarith

end Det

section Views

public theorem as31_card_roundOrder (σ : ℕ) : Fintype.card (RoundOrder σ) = 2 * σ + 1 := by
  let e : RoundOrder σ ≃ Unit ⊕ Fin σ ⊕ Fin σ :=
    { toFun := fun
        | .prev => .inl ()
        | .search t => .inr (.inl t)
        | .aux t => .inr (.inr t)
      invFun := fun
        | .inl _ => .prev
        | .inr (.inl t) => .search t
        | .inr (.inr t) => .aux t
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | t | t <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  ring

public theorem as31_card_roundFams_le {n : ℕ} (ctx : Section74Context n) :
    (roundFams31 ctx).card ≤ 3 * ctx.σ + 1 := by
  unfold roundFams31
  exact card_image_le.trans ((card_filter_le _ _).trans (by rw [card_univ, RoundLeg.card_eq]))

@[expose] public noncomputable def as31Views (σ : ℕ) (ρ : ℝ) : ℝ :=
  (2 * σ + 1) * (3 * ρ + 1) + (3 * σ + 1) * (3 * ρ + 5 * (ρ + 4) ^ 4 + 1)

public theorem as31_viewsCount_le {n : ℕ} (ctx : Section74Context n) {ρ : ℝ} (j : ℕ)
    (EZo : RoundOrder ctx.σ → ℝ)
    (EZf Eq : RoundRowFamily → ℝ) (hZo0 : ∀ o, 0 ≤ EZo o) (hZo : ∀ o, EZo o ≤ 3 * ρ)
    (hZf : ∀ f, EZf f ≤ 3 * ρ)
    (hq : ∀ f, Eq f ≤ 5 * (ρ + 4) ^ 4) :
    ∑ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < j then 0 else EZo o + 1) +
        ∑ f ∈ roundFams31 ctx, (EZf f + Eq f + 1) ≤ as31Views ctx.σ ρ := by
  have hρ : 0 ≤ ρ := by
    by_cases h : Nonempty (RoundOrder ctx.σ)
    · obtain ⟨o⟩ := h; linarith [hZo0 o, hZo o]
    · exact absurd ⟨RoundOrder.prev⟩ h
  have s1 : ∑ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < j then 0 else EZo o + 1) ≤
      ∑ _o : RoundOrder ctx.σ, (3 * ρ + 1) := by
    refine sum_le_sum fun o _ => ?_
    split_ifs
    · linarith
    · linarith [hZo o]
  have s2 : ∑ f ∈ roundFams31 ctx, (EZf f + Eq f + 1) ≤
      ∑ _f ∈ roundFams31 ctx, (3 * ρ + 5 * (ρ + 4) ^ 4 + 1) :=
    sum_le_sum fun f _ => by linarith [hZf f, hq f]
  rw [sum_const, card_univ, as31_card_roundOrder, nsmul_eq_mul] at s1
  rw [sum_const, nsmul_eq_mul] at s2
  have hc : ((roundFams31 ctx).card : ℝ) ≤ 3 * ctx.σ + 1 := by
    exact_mod_cast as31_card_roundFams_le ctx
  have s3 : ((roundFams31 ctx).card : ℝ) * (3 * ρ + 5 * (ρ + 4) ^ 4 + 1) ≤
      (3 * ctx.σ + 1) * (3 * ρ + 5 * (ρ + 4) ^ 4 + 1) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  unfold as31Views
  push_cast at s1
  linarith

public theorem as31Views_le {ρ : ℝ} (hρ : 1 ≤ ρ) : as31Views 36 ρ ≤ 341353 * ρ ^ 4 := by
  unfold as31Views
  have h1 : 3 * ρ + 1 ≤ 4 * ρ ^ 4 := by nlinarith [pow_le_pow_right₀ hρ (by norm_num : 1 ≤ 4)]
  have h2 : (ρ + 4) ^ 4 ≤ 625 * ρ ^ 4 := by
    have : ρ + 4 ≤ 5 * ρ := by linarith
    calc (ρ + 4) ^ 4 ≤ (5 * ρ) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
      _ = 625 * ρ ^ 4 := by ring
  push_cast
  nlinarith

variable {n : ℕ}

public theorem as31_orders_le (cB cg : ℕ) (hn : 1 ≤ n) (ctx : Section74Context n)
    (hΔ : ctx.Δ = p31Delta n) :
    (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) *
        ((ctx.activeRounds : ℝ) * ((2 * 36 + 1) * (3 * (p31Rho n : ℝ) + 1))) ≤
      140160 * cg * (6 * cB + 1) * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((31 : ℝ) / 16)) := by
  obtain ⟨-, t2, -, -, -, -, -, -⟩ := p31_terms_le hn
  obtain ⟨D1, ρ1, -, -, -, -⟩ := as31_param_facts hn
  have hU := as31_viewsUnit_le cB cg hn
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * p31Delta n := by
    have := ctx.rounds_spec.2.2.2.1; rw [hΔ] at this; exact_mod_cast this
  set Λ := Real.log n + 1
  set W := (n : ℝ) ^ ((31 : ℝ) / 16)
  set ρ := (p31Rho n : ℝ)
  set D := (p31Delta n : ℝ)
  have hρ4 : 3 * ρ + 1 ≤ 4 * ρ := by linarith
  calc (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) *
        ((ctx.activeRounds : ℝ) * ((2 * 36 + 1) * (3 * ρ + 1)))
      ≤ (12 * cg * (6 * cB + 1) * n * Λ ^ 2) * ((5 * D) * ((2 * 36 + 1) * (4 * ρ))) := by
        gcongr
    _ = 17520 * cg * (6 * cB + 1) * Λ ^ 2 * (D * n * ρ) := by ring
    _ ≤ 17520 * cg * (6 * cB + 1) * Λ ^ 2 * (8 * W) := by gcongr
    _ = 140160 * cg * (6 * cB + 1) * (Λ ^ 2 * W) := by ring

public theorem as31_views_le (cB cg : ℕ) (hn : 1 ≤ n) (ctx : Section74Context n)
    (hΔ : ctx.Δ = p31Delta n) :
    (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) *
        ((ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n)) ≤
      10486364160 * cg * (6 * cB + 1) * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((31 : ℝ) / 16)) := by
  obtain ⟨-, -, -, -, -, t6, -, -⟩ := p31_terms_le hn
  obtain ⟨D1, ρ1, -, -, -, -⟩ := as31_param_facts hn
  have hU := as31_viewsUnit_le cB cg hn
  have hV := as31Views_le ρ1
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * p31Delta n := by
    have := ctx.rounds_spec.2.2.2.1; rw [hΔ] at this; exact_mod_cast this
  have hV0 : 0 ≤ as31Views 36 (p31Rho n) := by unfold as31Views; positivity
  set Λ := Real.log n + 1
  set W := (n : ℝ) ^ ((31 : ℝ) / 16)
  set ρ := (p31Rho n : ℝ)
  set D := (p31Delta n : ℝ)
  calc (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) * ((ctx.activeRounds : ℝ) * as31Views 36 ρ)
      ≤ (12 * cg * (6 * cB + 1) * n * Λ ^ 2) * ((5 * D) * (341353 * ρ ^ 4)) := by
        gcongr
    _ = 20481180 * cg * (6 * cB + 1) * Λ ^ 2 * (D * n * ρ ^ 4) := by ring
    _ ≤ 20481180 * cg * (6 * cB + 1) * Λ ^ 2 * (512 * W) := by gcongr
    _ = 10486364160 * cg * (6 * cB + 1) * (Λ ^ 2 * W) := by ring

end Views

section Absorb

public theorem as31_absorb {ε : ℝ} (hε : 0 < ε) :
    ∃ CΛ : ℝ, 0 < CΛ ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 →
      (n : ℝ) ^ ε' * (Real.log n + 1) ^ 2 * (n : ℝ) ^ ((31 : ℝ) / 16) ≤
          CΛ * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) ∧
        (n : ℝ) ^ ε' * (Real.log n + 1) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) ≤
          CΛ * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) ∧
        (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε) ∧
        (n : ℝ) ^ ((31 : ℝ) / 16) ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C0, hC0, h0⟩ := p31_log_pow_le (by positivity : 0 < ε / 4) 2
  refine ⟨C0, hC0, fun n hn ε' hε'0 hε'1 ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x0 : (0 : ℝ) < n := by linarith
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hP : (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le x1 hε'1
  have hP0 : 0 ≤ (n : ℝ) ^ ε' := by positivity
  have hL := h0 n hn
  have hΛ : Real.log n + 1 ≤ C0 * (n : ℝ) ^ (ε / 4) := by
    have : Real.log n + 1 ≤ (Real.log n + 1) ^ 2 := by nlinarith
    linarith
  have e1 : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((31 : ℝ) / 16) =
      (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by
    rw [← Real.rpow_add x0, ← Real.rpow_add x0]; congr 1; ring
  have e2 : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) =
      (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
    rw [← Real.rpow_add x0, ← Real.rpow_add x0]; congr 1; ring
  have m1 : (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have m2 : (n : ℝ) ^ ((31 : ℝ) / 16) ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have W0 : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 16) := by positivity
  have V0 : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by positivity
  have Q0 : 0 ≤ (n : ℝ) ^ (ε / 4) := by positivity
  refine ⟨?_, ?_, m1, m2⟩
  · calc (n : ℝ) ^ ε' * (Real.log n + 1) ^ 2 * (n : ℝ) ^ ((31 : ℝ) / 16)
        ≤ (n : ℝ) ^ (ε / 4) * (C0 * (n : ℝ) ^ (ε / 4)) * (n : ℝ) ^ ((31 : ℝ) / 16) := by
          gcongr
      _ = C0 * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((31 : ℝ) / 16)) := by ring
      _ = C0 * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by rw [e1]
      _ ≤ C0 * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := mul_le_mul_of_nonneg_left m1 hC0.le
  · calc (n : ℝ) ^ ε' * (Real.log n + 1) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)
        ≤ (n : ℝ) ^ (ε / 4) * (C0 * (n : ℝ) ^ (ε / 4)) *
            (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by
          gcongr
      _ = C0 * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) *
            (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) := by ring
      _ = C0 * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by rw [e2]

public theorem as31_succ_rpow_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    ((n : ℝ) + 1) ^ s ≤ (2 : ℝ) ^ s * (n : ℝ) ^ s := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

end Absorb

section Terms

public theorem as31_prefix_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (prefixSteps31X n : ℝ) ≤ C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, C0, h⟩ := prefixSteps31X_asymptotic hε
  refine ⟨C * (2 : ℝ) ^ ((31 : ℝ) / 16 + ε), by positivity, fun n hn ↦ ?_⟩
  have := as31_succ_rpow_le hn (s := (31 : ℝ) / 16 + ε) (by positivity)
  calc (prefixSteps31X n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := h n
    _ ≤ C * ((2 : ℝ) ^ ((31 : ℝ) / 16 + ε) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) :=
        mul_le_mul_of_nonneg_left this C0
    _ = _ := by ring

public theorem as31_lateEarly_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (lateEarlySteps31X n : ℝ) ≤ C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, C0, h⟩ := lateEarlySteps31X_asymptotic hε
  refine ⟨C * (2 : ℝ) ^ ((31 : ℝ) / 16 + ε), by positivity, fun n hn ↦ ?_⟩
  have := as31_succ_rpow_le hn (s := (31 : ℝ) / 16 + ε) (by positivity)
  calc (lateEarlySteps31X n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := h n
    _ ≤ C * ((2 : ℝ) ^ ((31 : ℝ) / 16 + ε) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) :=
        mul_le_mul_of_nonneg_left this C0
    _ = _ := by ring

public theorem as31_orders_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cg : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ctx : Section74Context n, ctx.Δ = p31Delta n →
      (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) *
          ((ctx.activeRounds : ℝ) * ((2 * 36 + 1) * (3 * (p31Rho n : ℝ) + 1))) ≤
        C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C2, hC2, h2⟩ := p31_log_pow_mul_le hε 2
  refine ⟨140160 * cg * (6 * cB + 1) * C2, by positivity, fun n hn ctx hΔ ↦ ?_⟩
  refine (as31_orders_le cB cg hn ctx hΔ).trans ?_
  have := mul_le_mul_of_nonneg_left (h2 n hn) (by positivity : (0 : ℝ) ≤ 140160 * cg * (6 * cB + 1))
  linarith

public theorem as31_views_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cg : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ctx : Section74Context n, ctx.Δ = p31Delta n →
      (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) *
          ((ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n)) ≤
        C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C2, hC2, h2⟩ := p31_log_pow_mul_le hε 2
  refine ⟨10486364160 * cg * (6 * cB + 1) * C2, by positivity, fun n hn ctx hΔ ↦ ?_⟩
  refine (as31_views_le cB cg hn ctx hΔ).trans ?_
  have := mul_le_mul_of_nonneg_left (h2 n hn)
    (by positivity : (0 : ℝ) ≤ 10486364160 * cg * (6 * cB + 1))
  linarith

public theorem as31_sumDet_asymptotic {ε : ℝ} (hε : 0 < ε) (T : ℕ → ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p31Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round31Det (queryConsts74 T C C1 ε' n cU) cg ctx L j else 0) : ℕ) : ℝ) ≤
        Cd * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨CΛ, hCΛ, habs⟩ := as31_absorb hε
  have hD0 : 0 ≤ as31DetC C C1 cU cg := by unfold as31DetC; positivity
  refine ⟨as31DetC C C1 cU cg * CΛ, by positivity, fun ε' h0 h1 n hn ctx L hσ hΔ hB ↦ ?_⟩
  refine (as31_sumDet_le T hC hC1 cU cg h0 hn ctx L hσ hΔ hB).trans ?_
  have := mul_le_mul_of_nonneg_left (habs n hn ε' h0 h1).1 hD0
  linarith

public theorem as31_coef_asymptotic {ε : ℝ} (hε : 0 < ε) (T : ℕ → ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ) {Kx : ℝ} (hKx : 0 ≤ Kx) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n → ∀ X : ℝ,
      X ≤ Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) →
      (round31Coef (queryConsts74 T C C1 ε' n cU) cg n : ℝ) * X ≤
        Cx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨CΛ, hCΛ, habs⟩ := as31_absorb hε
  have hK0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  refine ⟨as31CoefC C C1 cU cg * Kx * CΛ, by positivity, fun ε' h0 h1 n hn X hX ↦ ?_⟩
  have hc := as31_coef_le T hC hC1 cU cg hn h0
  have hb := (habs n hn ε' h0 h1).2.1
  have V0 : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by positivity
  calc (round31Coef (queryConsts74 T C C1 ε' n cU) cg n : ℝ) * X
      ≤ (round31Coef (queryConsts74 T C C1 ε' n cU) cg n : ℝ) *
          (Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) :=
        mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
    _ ≤ (as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1))) *
          (Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = as31CoefC C C1 cU cg * Kx *
          ((n : ℝ) ^ ε' * (Real.log n + 1) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) := by ring
    _ ≤ as31CoefC C C1 cU cg * Kx * (CΛ * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end Terms

section Glue

variable {n : ℕ}

public theorem as31_loopCharge_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round31Charge K cg ctx L raw u j else 0) =
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round31Det K cg ctx L j else 0) +
        round31Coef K cg n * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          ∑ leg : RoundLeg ctx.σ, legCost31 ctx L raw u j leg else 0) +
        viewsUnit31 K.T cg n * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          views31Count ctx raw j else 0) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · exact round31Charge_eq K cg ctx L raw u j
  · simp

public theorem as31_lintegral_affine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a b c : ℕ) (f g : Ω → ℕ)
    (hf : Measurable fun ω => (f ω : ℝ≥0∞)) {X Y : ℝ}
    (hX : ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal X)
    (hY : ∫⁻ ω, (g ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal Y) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) :
    ∫⁻ ω, ((a + b * f ω + c * g ω : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((a : ℝ) + b * X + c * Y) := by
  have e : ∀ ω, ((a + b * f ω + c * g ω : ℕ) : ℝ≥0∞) =
      ((a : ℝ≥0∞) + (b : ℝ≥0∞) * (f ω : ℝ≥0∞)) + (c : ℝ≥0∞) * (g ω : ℝ≥0∞) := by
    intro ω; push_cast; ring
  simp_rw [e]
  rw [lintegral_add_left ((hf.const_mul _).const_add _), lintegral_add_left measurable_const,
    lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top b),
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top c),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  gcongr

public theorem as31_expected_loop_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Ω → Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Ω → Draws31 ctx)
    (hmeas : Measurable fun ω => ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      ∑ leg : RoundLeg ctx.σ, legCost31 ctx L (raw ω) (u ω) j leg else 0) : ℕ) : ℝ≥0∞))
    {X Y : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hX : ∫⁻ ω, ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      ∑ leg : RoundLeg ctx.σ, legCost31 ctx L (raw ω) (u ω) j leg else 0) : ℕ) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal X)
    (hY : ∫⁻ ω, ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      views31Count ctx (raw ω) j else 0) : ℕ) : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal Y) :
    ∫⁻ ω, ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round31Charge K cg ctx L (raw ω) (u ω) j else 0) : ℕ) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round31Det K cg ctx L j else 0) : ℕ) : ℝ) +
        (round31Coef K cg n : ℝ) * X + (viewsUnit31 K.T cg n : ℝ) * Y) := by
  simp_rw [as31_loopCharge_eq K cg ctx L]
  exact as31_lintegral_affine μ _ _ _ _ _ hmeas hX hY X0 Y0

public theorem as31_lintegral_views31Count_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ctx : Section74Context n)
    (raw : Ω → Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (mZ : ∀ o, Measurable fun ω => (gordZ31 ctx (raw ω) o : ℝ≥0∞))
    (mF : ∀ f, Measurable fun ω => (famZ31 ctx (raw ω) j f : ℝ≥0∞))
    (mQ : ∀ f, Measurable fun ω => (repQ31 ctx (raw ω) j f : ℝ≥0∞))
    (hZ : ∀ o, ∫⁻ ω, (gordZ31 ctx (raw ω) o : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (3 * ρ))
    (hF : ∀ f, ∫⁻ ω, (famZ31 ctx (raw ω) j f : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (3 * ρ))
    (hQ : ∀ f, ∫⁻ ω, (repQ31 ctx (raw ω) j f : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (5 * (ρ + 4) ^ 4)) :
    ∫⁻ ω, (views31Count ctx (raw ω) j : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (as31Views ctx.σ ρ) := by
  set F := roundFams31 ctx
  let g : RoundOrder ctx.σ → Ω → ℝ≥0∞ := fun o ω =>
    if o = .prev ∧ 0 < (j : ℕ) then 0 else (gordZ31 ctx (raw ω) (roundSlot31 ctx j o) : ℝ≥0∞) + 1
  let h : RoundRowFamily → Ω → ℝ≥0∞ := fun f ω =>
    (famZ31 ctx (raw ω) j f : ℝ≥0∞) + (repQ31 ctx (raw ω) j f : ℝ≥0∞) + 1
  have e : ∀ ω, (views31Count ctx (raw ω) j : ℝ≥0∞) = ∑ o, g o ω + ∑ f ∈ F, h f ω := by
    intro ω
    simp only [views31Count, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, g, h, F]
  have mg : ∀ o, Measurable (g o) := by
    intro o
    by_cases hc : o = .prev ∧ 0 < (j : ℕ)
    · simp only [g, ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact measurable_const
    · simp only [g, ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact (mZ _).add_const 1
  have mh : ∀ f, Measurable (h f) := fun f => ((mF f).add (mQ f)).add_const 1
  have ig : ∀ o, ∫⁻ ω, g o ω ∂μ ≤ ENNReal.ofReal (3 * ρ + 1) := by
    intro o
    by_cases hc : o = .prev ∧ 0 < (j : ℕ)
    · simp only [g, ite_eq_left_of_eq_true _ _ (eq_true hc), lintegral_zero]; exact zero_le
    · simp only [g, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
      gcongr
      exact hZ _
  have ih : ∀ f, ∫⁻ ω, h f ω ∂μ ≤ ENNReal.ofReal (3 * ρ + 5 * (ρ + 4) ^ 4 + 1) := by
    intro f
    simp only [h]
    rw [lintegral_add_right _ measurable_const, lintegral_add_left (mF f), lintegral_const,
      measure_univ, mul_one, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
    gcongr
    · exact hF f
    · exact hQ f
  simp_rw [e]
  rw [lintegral_add_left (Finset.measurable_sum _ fun o _ => mg o),
    lintegral_finsetSum _ fun o _ => mg o, lintegral_finsetSum _ fun f _ => mh f]
  calc ∑ o, ∫⁻ ω, g o ω ∂μ + ∑ f ∈ F, ∫⁻ ω, h f ω ∂μ
      ≤ ∑ _o : RoundOrder ctx.σ, ENNReal.ofReal (3 * ρ + 1) +
          ∑ _f ∈ F, ENNReal.ofReal (3 * ρ + 5 * (ρ + 4) ^ 4 + 1) :=
        add_le_add (sum_le_sum fun o _ => ig o) (sum_le_sum fun f _ => ih f)
    _ = ENNReal.ofReal (((2 * ctx.σ + 1 : ℕ) : ℝ) * (3 * ρ + 1) +
          (F.card : ℝ) * (3 * ρ + 5 * (ρ + 4) ^ 4 + 1)) := by
        rw [sum_const, sum_const, card_univ, as31_card_roundOrder, nsmul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_add (p := ((2 * ctx.σ + 1 : ℕ) : ℝ) * (3 * ρ + 1)) (by positivity)
            (by positivity),
          ENNReal.ofReal_mul (p := ((2 * ctx.σ + 1 : ℕ) : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := ((F.card : ℕ) : ℝ)) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (as31Views ctx.σ ρ) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : (F.card : ℝ) ≤ 3 * ctx.σ + 1 := by
          exact_mod_cast as31_card_roundFams_le ctx
        have := mul_le_mul_of_nonneg_right hc
          (by positivity : (0 : ℝ) ≤ 3 * ρ + 5 * (ρ + 4) ^ 4 + 1)
        unfold as31Views
        push_cast
        linarith

end Glue

section Total

public theorem as31_total {ε : ℝ} (hε : 0 < ε) (cB cU cg : ℕ) {C C1 : ℝ} (hC : 0 ≤ C)
    (hC1 : 0 ≤ C1) {Kx Ke : ℝ} (hKx : 0 ≤ Kx) (hKe : 0 ≤ Ke) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p31Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ∀ X Y E : ℝ, X ≤ Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) →
        Y ≤ (ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n) →
        E ≤ Ke * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) →
        (prefixSteps31X n : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
            ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + E +
            ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
              round31Det (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L j
                else 0) : ℕ) : ℝ) +
            (round31Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ) * X +
            (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) * Y ≤
          Cst * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨Cp, Cp0, hp⟩ := as31_prefix_le hε
  obtain ⟨CΛ, CΛ0, habs⟩ := as31_absorb hε
  obtain ⟨Cd, Cd0, hd⟩ := as31_sumDet_asymptotic hε (bfsSteps74 cB) hC hC1 cU cg
  obtain ⟨Cx, Cx0, hx⟩ := as31_coef_asymptotic hε (bfsSteps74 cB) hC hC1 cU cg hKx
  obtain ⟨Cv, Cv0, hv⟩ := as31_views_asymptotic hε cB cg
  refine ⟨Cp + 3504 * 33 + 1 + 48 * cg + Ke + Cd + Cx + Cv + 1, by positivity,
    fun ε' h0 h1 n hn ctx L hσ hΔ hB X Y E hX hY hE ↦ ?_⟩
  obtain ⟨D1, -, hDn, hD, -, W1⟩ := as31_param_facts hn
  obtain ⟨-, -, hm1, hm2⟩ := habs n hn ε' h0 h1
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * p31Delta n := by
    have := ctx.rounds_spec.2.2.2.1; rw [hΔ] at this; exact_mod_cast this
  set Z := (n : ℝ) ^ ((31 : ℝ) / 16 + ε)
  set W := (n : ℝ) ^ ((31 : ℝ) / 16)
  set V := (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)
  set D := (p31Delta n : ℝ)
  have Z1 : 1 ≤ Z := W1.trans hm2

  have htab : ((33 * table74Len ctx + 1 : ℕ) : ℝ) ≤ (3504 * 33 + 1) * Z := by
    have e : ((33 * table74Len ctx + 1 : ℕ) : ℝ) = 33 * ((5 * D + 1) * (73 * n)) + 1 := by
      unfold table74Len Section74Context.rounds
      rw [hσ, hΔ]; push_cast; ring
    rw [e]
    have hDn1 : 1 * (n : ℝ) ≤ D * n := mul_le_mul_of_nonneg_right D1 (Nat.cast_nonneg _)
    have : (5 * D + 1) * (73 * (n : ℝ)) ≤ 438 * (D * n) := by linarith
    linarith
  have hglue : ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) ≤ 48 * cg * Z := by
    push_cast
    have : (cg : ℝ) * ((ctx.activeRounds : ℝ) + 1) ≤ cg * (6 * D) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : (cg : ℝ) * (6 * D) ≤ cg * (48 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hE' : E ≤ Ke * Z := hE.trans (mul_le_mul_of_nonneg_left hm1 hKe)
  have hdet := hd ε' h0 h1 n hn ctx L hσ hΔ hB
  have hcx := hx ε' h0 h1 n hn X hX
  have hvy : (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) * Y ≤ Cv * Z :=
    (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _)).trans (hv n hn ctx hΔ)
  have hpre := hp n hn
  have : (Cp + 3504 * 33 + 1 + 48 * cg + Ke + Cd + Cx + Cv + 1) * Z =
      Cp * Z + (3504 * 33 + 1) * Z + 48 * cg * Z + Ke * Z + Cd * Z + Cx * Z + Cv * Z + Z := by
    ring
  rw [this]
  linarith

end Total

#print axioms ImproveAudit.as31_lg_le
#print axioms ImproveAudit.as31_T_le
#print axioms ImproveAudit.as31_viewsUnit_le
#print axioms ImproveAudit.as31_one_le_P
#print axioms ImproveAudit.as31_Qg_le
#print axioms ImproveAudit.as31_Ag_le
#print axioms ImproveAudit.as31_Kg_le
#print axioms ImproveAudit.as31_c5_le
#print axioms ImproveAudit.as31_coef_le
#print axioms ImproveAudit.as31_card_filter_lt_le
#print axioms ImproveAudit.as31_sum_ite_const_le
#print axioms ImproveAudit.as31_sum_ite_le_range
#print axioms ImproveAudit.as31_sum_piece_card_le
#print axioms ImproveAudit.as31_pieceGrpCount_le
#print axioms ImproveAudit.as31_geoFix_le
#print axioms ImproveAudit.as31_bdUpdates_eq
#print axioms ImproveAudit.as31_sum_bdUpdates_le
#print axioms ImproveAudit.as31_round31Det_eq
#print axioms ImproveAudit.as31_sumDet_le_nat
#print axioms ImproveAudit.as31_param_facts
#print axioms ImproveAudit.as31_large_le
#print axioms ImproveAudit.as31_sumDet_le
#print axioms ImproveAudit.as31_card_roundOrder
#print axioms ImproveAudit.as31_card_roundFams_le
#print axioms ImproveAudit.as31_viewsCount_le
#print axioms ImproveAudit.as31Views_le
#print axioms ImproveAudit.as31_orders_le
#print axioms ImproveAudit.as31_views_le
#print axioms ImproveAudit.as31_absorb
#print axioms ImproveAudit.as31_succ_rpow_le
#print axioms ImproveAudit.as31_prefix_le
#print axioms ImproveAudit.as31_lateEarly_le
#print axioms ImproveAudit.as31_orders_asymptotic
#print axioms ImproveAudit.as31_views_asymptotic
#print axioms ImproveAudit.as31_sumDet_asymptotic
#print axioms ImproveAudit.as31_coef_asymptotic
#print axioms ImproveAudit.as31_loopCharge_eq
#print axioms ImproveAudit.as31_lintegral_affine
#print axioms ImproveAudit.as31_expected_loop_le
#print axioms ImproveAudit.as31_lintegral_views31Count_le
#print axioms ImproveAudit.as31_total

end ImproveAudit
