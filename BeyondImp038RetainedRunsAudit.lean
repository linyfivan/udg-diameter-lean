module

public import BeyondImp036OrderAudit
public import BeyondImp037HRunsAudit
public import BeyondImp038LedgerAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038RetainedRuns

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Order BeyondImp033Charge BeyondImp033Layout BeyondImp036Partition
  BeyondImp036SparseVar BeyondImp036Sample BeyondImp036Anchor BeyondImp036Runs BeyondImp036Order
  BeyondImp035Partition BeyondImp037HRuns BeyondImp038Ledger

section Defs

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)

@[expose] public noncomputable def sparseHRunsOrd38 (D j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Fin n ≃ Fin n) : ℕ :=
  ∑ v ∈ (hAll ctx L j (t.val + 1) Ps).filter (batchOf L D · = none), runs3 ctx j t π v

@[expose] public noncomputable def sparseHRuns38 (j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (u : Draws33 ctx) : ℕ :=
  sparseHRunsOrd38 ctx L ctx.Δ j t Ps (sparseOrd36 ctx L ctx.Δ t j u [])

@[expose] public noncomputable def retainedRunsOrd38 (D j : ℕ) (Ps : Finset (Fin L.count))
    (π : Fin ctx.σ → Fin n ≃ Fin n) {K : ℕ} (u : Fin K → Fin n) : ℕ :=
  ordinaryRuns36 ctx j u + ∑ t : Fin ctx.σ, sparseHRunsOrd38 ctx L D j t Ps (π t)

@[expose] public noncomputable def retainedRuns38 (j : ℕ) (u : Draws33 ctx) : ℕ :=
  ordinaryRuns36 ctx j u + ∑ t : Fin ctx.σ, sparseHRuns38 ctx L j t (selected35 ctx L) u

public theorem retainedRuns38_eq (j : ℕ) (u : Draws33 ctx) :
    retainedRuns38 ctx L j u = retainedRunsOrd38 ctx L ctx.Δ j (selected35 ctx L)
      (fun t => sparseOrd36 ctx L ctx.Δ t j u []) u := rfl

public theorem pi36_none_eq (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count)) (j : ℕ)
    (u : Draws33 ctx) :
    pi36 ctx L ctx.Δ t Ps (fun _ _ => []) (fun _ _ _ => []) j none u =
      sparseOrd36 ctx L ctx.Δ t j u [] := rfl

@[expose] public noncomputable def sparsePieceRuns38 (D j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  ∑ p ∈ Ps, batchRuns ctx L p j (t.val + 1)
    ((routeSet33 ctx L j (t.val + 1) p .h).filter (batchOf L D · = none)) (batchOf L D) π

@[expose] public noncomputable def densePieceRuns38 (D j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  ∑ p ∈ Ps, batchRuns ctx L p j (t.val + 1)
    ((routeSet33 ctx L j (t.val + 1) p .h).filter (fun v => ¬ batchOf L D v = none))
    (batchOf L D) π

end Defs

section Sanity

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem hRunsRound_eq_sparse_add_dense38 (j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    hRunsRound ctx L D j t Ps π =
      sparsePieceRuns38 ctx L D j t Ps π + densePieceRuns38 ctx L D j t Ps π := by
  unfold hRunsRound sparsePieceRuns38 densePieceRuns38
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold batchRuns
  exact (sum_filter_add_sum_filter_not _ _ _).symm

public theorem sparsePieceRuns38_le_hRunsRound (j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    sparsePieceRuns38 ctx L D j t Ps π ≤ hRunsRound ctx L D j t Ps π := by
  rw [hRunsRound_eq_sparse_add_dense38]
  exact Nat.le_add_right _ _

public theorem sparsePieceRuns38_le (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    sparsePieceRuns38 ctx L D j t Ps π ≤ sparseHRunsOrd38 ctx L D j t Ps (π none) := by
  unfold sparsePieceRuns38 sparseHRunsOrd38 hAll
  rw [filter_biUnion, sum_biUnion ((routeSet33_pairwiseDisjoint ctx L j (t.val + 1) Ps .h).mono
    fun p => filter_subset _ _)]
  refine sum_le_sum fun p _ => ?_
  unfold batchRuns
  refine sum_le_sum fun v hv => ?_
  rw [(mem_filter.1 hv).2]
  unfold runs3
  have h1 := ch31Runs_le_globalRuns33 ctx L j p (.cumulative (t.val + 1 - 1)) (π none) v
  have h2 := ch31Runs_le_globalRuns33 ctx L j p (.typed (t.val + 1)) (π none) v
  have h3 := ch31Runs_le_globalRuns33 ctx L j p (.cumulative (t.val + 1)) (π none) v
  omega

public theorem sparseHRunsOrd38_le_global (j : ℕ) (t : Fin ctx.σ) (Ps : Finset (Fin L.count))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    sparseHRunsOrd38 ctx L D j t Ps (π none) ≤
      ∑ v ∈ hAll ctx L j (t.val + 1) Ps, runs3 ctx j t (π (batchOf L D v)) v := by
  rw [sum_hAll_split ctx L D j t Ps π]
  exact Nat.le_add_right _ _

public theorem retainedRunsOrd38_le_global (j : ℕ) (Ps : Finset (Fin L.count))
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) {K : ℕ} (u : Fin K → Fin n) :
    retainedRunsOrd38 ctx L D j Ps (fun t => π t none) u ≤
      ordinaryRuns36 ctx j u + ∑ t : Fin ctx.σ,
        ∑ v ∈ hAll ctx L j (t.val + 1) Ps, runs3 ctx j t (π t (batchOf L D v)) v := by
  unfold retainedRunsOrd38
  exact Nat.add_le_add_left (sum_le_sum fun t _ => sparseHRunsOrd38_le_global ctx L D j t Ps (π t))
    _

public theorem ordinaryRuns36_le_retainedRuns38 (j : ℕ) (u : Draws33 ctx) :
    ordinaryRuns36 ctx j u ≤ retainedRuns38 ctx L j u := Nat.le_add_right _ _

public theorem sparseHRunsOrd38_eq_zero_of_dense (j : ℕ) (t : Fin ctx.σ)
    (Ps : Finset (Fin L.count)) (π : Fin n ≃ Fin n)
    (h : ∀ v ∈ hAll ctx L j (t.val + 1) Ps, batchOf L D v ≠ none) :
    sparseHRunsOrd38 ctx L D j t Ps π = 0 := by
  unfold sparseHRunsOrd38
  rw [filter_false_of_mem h, sum_empty]

end Sanity

public theorem sparse38_arith (P N d ρ lam C E Ls Ld : ℝ) (hP0 : 0 < P) (hN1 : 1 ≤ N)
    (hd1 : 1 ≤ d) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 6 * d) (hlam2 : 1 / 2 ≤ lam) (hC : 0 ≤ C)
    (hLs : Ls + 1 ≤ d ^ 2) (hLd : Ld + 1 ≤ d) (hLs0 : 0 ≤ Ls) (hLd0 : 0 ≤ Ld) (hN3 : N ^ 3 ≤ P)
    (hE : E = (d + 1) ^ 7) :
    ρ * (3 * (P * (16 * C * N + 93 * C * N * lam * (d ^ 2) ^ 3 +
        2 * N * (8 * N * lam / d ^ 2)) + (Ls + 1) * N ^ 3) + 3 * (P * N)) ≤
      P * ((2250 * C + 230544) * N * E * lam + 1056 * N ^ 2 * lam / d) := by
  have ar := hRuns38_arith P N d ρ lam C E Ls Ld hP0 hN1 hd1 hρ hlam2 hC hLs hLd hLs0 hLd0 hN3 hE
  have hd0 : 0 < d := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have e : P * (48 * C * N * ρ + 279 * C * N * lam * ρ * d ^ 6 + 48 * N ^ 2 * lam * ρ / d ^ 2 +
        19206 * ρ * N + 768 * N ^ 2 * lam / d) +
      (3 * ρ * (Ls + 1) * N ^ 3 + 3 * ρ * (Ld + 1) * N ^ 3) =
      ρ * (3 * (P * (16 * C * N + 93 * C * N * lam * (d ^ 2) ^ 3 +
        2 * N * (8 * N * lam / d ^ 2)) + (Ls + 1) * N ^ 3) + 3 * (P * N)) +
      (P * (19203 * ρ * N + 768 * N ^ 2 * lam / d) + 3 * ρ * (Ld + 1) * N ^ 3) := by
    field_simp
    ring
  have s1 : 0 ≤ P * (19203 * ρ * N + 768 * N ^ 2 * lam / d) := by
    have : 0 ≤ 768 * N ^ 2 * lam / d := div_nonneg (by positivity) hd0.le
    have : 0 ≤ 19203 * ρ * N := by positivity
    positivity
  have s2 : 0 ≤ 3 * ρ * (Ld + 1) * N ^ 3 := by positivity
  linarith

section Expect

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem sparseHRuns38_uavg_le_D (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    (t : Fin ctx.σ) (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : ℕ → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n, (ordList (π j u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (sparseHRunsOrd38 ctx L D j t (Ps j) (π j u) : ℝ)) ≤
      (2250 * (anchorConst 81 : ℝ) + 230544) * n * ((D : ℝ) + 1) ^ 7 *
          Real.log ((n : ℝ) + 2) +
        1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hP0 : (0 : ℝ) < ((n : ℝ) + 2) ^ 8 := by positivity

  have hpt : ∀ u : Fin (D ^ 2) → Fin n,
      ∑ j ∈ Js, (sparseHRunsOrd38 ctx L D j t (Ps j) (π j u) : ℝ) ≤
        ∑ j ∈ Js, bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) (ordList (π j u)) :=
    fun u => sum_le_sum fun j _ => sparse_runs_le_bitRuns3 ctx L D j t (Ps j) (π j u)
  have havg := (uavg_mono hpt).trans_eq (uavg_sum Js fun j u =>
    bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
      (SparseCentre L D)) (ordList (π j u)))
  have hcast : (((D ^ 2 : ℕ) : ℝ)) = (D : ℝ) ^ 2 := by push_cast; ring
  have htau : tau n (D ^ 2) = 8 * (n : ℝ) * Real.log ((n : ℝ) + 2) / (D : ℝ) ^ 2 := by
    unfold tau
    rw [hcast]

  have hj : ∀ j ∈ Js, ((n : ℝ) + 2) ^ 8 * uavg (fun u : Fin (D ^ 2) → Fin n =>
      bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (SparseCentre L D)) (ordList (π j u))) ≤
      3 * (((n : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * n +
          93 * (anchorConst 81 : ℝ) * n * Real.log ((n : ℝ) + 2) * ((D : ℝ) ^ 2) ^ 3 +
          2 * (n : ℝ) * (8 * (n : ℝ) * Real.log ((n : ℝ) + 2) / (D : ℝ) ^ 2)) +
          ((Nat.log 2 (D ^ 2) : ℝ) + 1) * (n : ℝ) ^ 3) + 3 * (((n : ℝ) + 2) ^ 8 * n) := by
    intro j hjJ
    have h := sparse_uavg_runs_multiscale ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
      (SparseCentre L D) (K := D ^ 2) (by positivity)
      (occ_sparseCentre' hval D) (fun u => ordList (π j u)) (fun u => ordList_nodup _)
      (hsp j hjJ)
    simp only [Fintype.card_fin] at h
    rw [hcast, htau] at h
    exact h
  have hS := sum_le_sum hj
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hS

  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hρ : (Js.card : ℝ) ≤ 6 * D := by
    have : (Js.card : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hJs
    linarith
  have hLs : ((Nat.log 2 (D ^ 2) : ℕ) : ℝ) + 1 ≤ (D : ℝ) ^ 2 := by
    have h1 : Nat.log 2 (D ^ 2) + 1 ≤ D ^ 2 := Nat.log_lt_self 2 (x := D ^ 2) (by positivity)
    exact_mod_cast h1
  have hLd : ((Nat.log 2 D : ℕ) : ℝ) + 1 ≤ (D : ℝ) := by
    have h1 : Nat.log 2 D + 1 ≤ D := Nat.log_lt_self 2 (x := D) hD.ne'
    exact_mod_cast h1
  have hN3 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 8 := by
    have := cube_le_add_two_pow_eight (x := (n : ℝ)) (Nat.cast_nonneg n)
    nlinarith
  have ar := sparse38_arith (((n : ℝ) + 2) ^ 8) n D Js.card (Real.log ((n : ℝ) + 2))
    (anchorConst 81 : ℝ) (((D : ℝ) + 1) ^ 7) (Nat.log 2 (D ^ 2) : ℕ) (Nat.log 2 D : ℕ) hP0 hN1
    hd1 (Nat.cast_nonneg _) hρ (half_le_log_add_two n) (Nat.cast_nonneg _) hLs hLd
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN3 rfl
  have key := (mul_le_mul_of_nonneg_left havg hP0.le).trans (hS.trans ar)
  exact le_of_mul_le_mul_left key hP0

public theorem uavg_sparseHRuns38_le (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (sparseHRunsOrd38 ctx L D j t (Ps j) (π t j u) : ℝ)) ≤
      hRunsBound38 ctx.σ n D := by
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, ∑ t : Fin ctx.σ, (sparseHRunsOrd38 ctx L D j t (Ps j) (π t j u) : ℝ)) =
      fun u => ∑ t : Fin ctx.σ, ∑ j ∈ range m,
        (sparseHRunsOrd38 ctx L D j t (Ps j) (π t j u) : ℝ) := by
    funext u
    rw [sum_comm]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range
      (fun j => (sparseHRunsOrd38 ctx L D j t (Ps j) (π t j u) : ℝ)) m
  rw [e, uavg_sum]
  unfold hRunsBound38
  calc _ ≤ ∑ _t : Fin ctx.σ, ((2250 * (anchorConst 81 : ℝ) + 230544) * n *
          ((D : ℝ) + 1) ^ 7 * Real.log ((n : ℝ) + 2) +
        1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) :=
        sum_le_sum fun t _ => sparseHRuns38_uavg_le_D ctx L D hn hD hval t (range m)
          (by rw [card_range]; exact hm) Ps (π t) (hsp t)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

public theorem uavg_retainedRuns38_le (hn : 0 < n) (hD : 1 ≤ D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, (retainedRunsOrd38 ctx L D j (Ps j) (fun t => π t j u) u : ℝ)) ≤
      runsBound38 ctx.σ n D := by
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, (retainedRunsOrd38 ctx L D j (Ps j) (fun t => π t j u) u : ℝ)) =
      fun u => ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ) +
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (sparseHRunsOrd38 ctx L D j t (Ps j) (π t j u) : ℝ) := by
    funext u
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold retainedRunsOrd38
    push_cast
    rfl
  rw [e, uavg_add]
  unfold runsBound38
  exact add_le_add (uavg_ordinaryRuns36_le ctx hn hD hm)
    (uavg_sparseHRuns38_le ctx L D hn (by omega) hval hm Ps π hsp)

public theorem uavg_activeRetainedRunsOrd38_le (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hval : L.Valid ctx.point ctx.Δ) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Draws33 ctx → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range ctx.activeRounds, ∀ u : Draws33 ctx,
      (ordList (π t j u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u y) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          retainedRunsOrd38 ctx L ctx.Δ j (Ps j) (fun t => π t j u) u else 0) : ℕ) : ℝ)) ≤
      runsBound38 ctx.σ n ctx.Δ := by
  have hmono : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          retainedRunsOrd38 ctx L ctx.Δ j (Ps j) (fun t => π t j u) u else 0) : ℕ) : ℝ)) ≤
      uavg (fun u : Fin (ctx.Δ ^ 2) → Fin n ↦ ∑ j : Fin ctx.activeRounds,
        (retainedRunsOrd38 ctx L ctx.Δ j (Ps j) (fun t => π t j u) u : ℝ)) := by
    refine uavg_mono fun u ↦ ?_
    have h := as31_sum_ite_le_range ctx.rounds ctx.activeRounds
      (fun i ↦ retainedRunsOrd38 ctx L ctx.Δ i (Ps i) (fun t => π t i u) u)
    beta_reduce at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact_mod_cast h
  exact hmono.trans (uavg_retainedRuns38_le ctx L ctx.Δ hn hΔ hval
    (by have := ctx.rounds_spec.2.2.2.1; omega) Ps π hsp)

public theorem uavg_activeRetainedRuns38_le (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hval : L.Valid ctx.point ctx.Δ) :
    uavg (fun u : Draws33 ctx =>
      ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then retainedRuns38 ctx L j u else 0) : ℕ) : ℝ)) ≤
      runsBound38 ctx.σ n ctx.Δ :=
  uavg_activeRetainedRunsOrd38_le ctx L hn hΔ hval (fun _ => selected35 ctx L)
    (fun t j u => sparseOrd36 ctx L ctx.Δ t j u [])
    (fun t j _ u => sparseOrd36_sorted ctx L ctx.Δ t j u [])

public theorem hruns_retained38 (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) (hval : L.Valid ctx.point ctx.Δ) :
    ∀ tab : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          (fun (_ : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
            (j : Fin ctx.rounds) ↦ retainedRuns38 ctx L j u) tab u j else 0) : ℕ) : ℝ)) ≤
      runsBound38 ctx.σ n ctx.Δ :=
  fun _ => uavg_activeRetainedRuns38_le ctx L hn hΔ hval

end Expect

end BeyondImp038RetainedRuns

#print axioms BeyondImp038RetainedRuns.retainedRuns38_eq
#print axioms BeyondImp038RetainedRuns.pi36_none_eq
#print axioms BeyondImp038RetainedRuns.hRunsRound_eq_sparse_add_dense38
#print axioms BeyondImp038RetainedRuns.sparsePieceRuns38_le_hRunsRound
#print axioms BeyondImp038RetainedRuns.sparsePieceRuns38_le
#print axioms BeyondImp038RetainedRuns.sparseHRunsOrd38_le_global
#print axioms BeyondImp038RetainedRuns.retainedRunsOrd38_le_global
#print axioms BeyondImp038RetainedRuns.ordinaryRuns36_le_retainedRuns38
#print axioms BeyondImp038RetainedRuns.sparseHRunsOrd38_eq_zero_of_dense
#print axioms BeyondImp038RetainedRuns.sparse38_arith
#print axioms BeyondImp038RetainedRuns.sparseHRuns38_uavg_le_D
#print axioms BeyondImp038RetainedRuns.uavg_sparseHRuns38_le
#print axioms BeyondImp038RetainedRuns.uavg_retainedRuns38_le
#print axioms BeyondImp038RetainedRuns.uavg_activeRetainedRunsOrd38_le
#print axioms BeyondImp038RetainedRuns.uavg_activeRetainedRuns38_le
#print axioms BeyondImp038RetainedRuns.hruns_retained38
