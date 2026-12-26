module

public import BeyondImp038TypeAudit
public import BeyondImp038LedgerAudit
public import BeyondImp038DenseMidAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038CostSum

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Expect
  BeyondImp033Spec BeyondImp033Route BeyondImp036Partition BeyondImp035Partition BeyondImp036Runs
  BeyondImp036Loop BeyondImp036Type BeyondImp036TwoBatch BeyondImp037Ledger
  BeyondImp038PersistentOr BeyondImp038PotentialBridge BeyondImp038DenseTree
  BeyondImp038DenseCharge BeyondImp038DenseCallSpec BeyondImp038ReqPrep BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Param

variable {n : ℕ}

public theorem potCoef38_eq_ledger (cp a n : ℕ) :
    BeyondImp038DenseCallSpec.potCoef38 cp a n = BeyondImp038Ledger.potCoef38 cp a n := rfl

public theorem denseTarget38_constants : DenseUnionTarget38 1008190 62640 1 :=
  BeyondImp038DenseMid.denseUnionTarget38_holds

section Pointwise

public theorem denseBase38_add (c c' : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    denseBase38 (c + c') ctx L u j t p g = denseBase38 c ctx L u j t p g + denseBase38 c' ctx L u j t p g := by
  unfold denseBase38; ring

public theorem sum_hB38_cumRows_le (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length ≤ denseLU38 ctx L u j t p g := by
  unfold denseLU38
  calc ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length
        = ∑ v ∈ hB38 ctx L j t p g,
            ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
        sum_congr rfl fun v _ ↦ ch31_length_eq ctx L j p _ _ v (cumRows36_runsOk38 v)
    _ ≤ _ := sum_le_sum_of_subset (hB38_sub_groupSites ctx L j t p g)

public theorem denseCall38_le_base (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    denseCall38 ctx L u j t p g ≤ denseBase38 1008294 ctx L u j t p g := by
  have hS := sum_hB38_cumRows_le ctx L u j t p g
  have hP : (L.piece p).card ≤ n := (card_le_univ _).trans (by simp)
  have hX : 0 < (nsH38 n + 1) ^ 2 := by positivity
  have e : (1008294 : ℕ) = 1008190 + 104 := rfl
  unfold denseCall38
  rw [e, denseBase38_add]
  have h104 : 50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
      104 * (L.piece p).card + 80 ≤ denseBase38 104 ctx L u j t p g := by
    unfold denseBase38
    have hY := Nat.le_mul_of_pos_left (1 + n + denseLA38 ctx L u j t p g +
      denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g) hX
    rw [mul_assoc]
    generalize (nsH38 n + 1) ^ 2 * (1 + n + denseLA38 ctx L u j t p g +
      denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g) = Z at hY ⊢
    omega
  omega

public theorem denseBase38_split (c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    denseBase38 c ctx L u j t p g = c * (nsH38 n + 1) ^ 2 * (n + 1) +
      c * (nsH38 n + 1) ^ 2 * (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g +
        denseLU38 ctx L u j t p g) := by
  unfold denseBase38; ring

end Pointwise

section Sums

public theorem cand36_sub_owned {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (j τ : ℕ) (p : Fin L.count) :
    cand36 ctx L j τ p ⊆ q5PieceGroups L p ∩ denseGroups L ctx.Δ := by
  intro g hg
  have hne := (Finset.mem_filter.1 hg).2
  refine Finset.mem_inter.2 ⟨?_, ?_⟩
  · have := owned_of_nonempty hv j τ p hne
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    exact this
  · simp only [denseGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hd
    rw [hBatch_some_empty ctx L j τ p hd] at hne
    simp at hne

public theorem sum_card_cand36_le {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (j τ : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ p ∈ Ps, (cand36 ctx L j τ p).card ≤ (denseGroups L ctx.Δ).card := by
  classical
  have disj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (q5PieceGroups L) := by
    intro p _ p' _ hpp'
    refine Finset.disjoint_left.2 fun g h h' ↦ hpp' ?_
    obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
    exact hp.symm.trans ((mem_q5PieceGroups hv p' g).1 h' v hg)
  have own := cand36_sub_owned ctx L hv j τ
  have dj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (cand36 ctx L j τ) := by
    intro p _ p' _ hpp'
    exact (disj (Set.mem_univ p) (Set.mem_univ p') hpp').mono
      (fun g hg ↦ (Finset.mem_inter.1 (own p hg)).1) (fun g hg ↦ (Finset.mem_inter.1 (own p' hg)).1)
  calc ∑ p ∈ Ps, (cand36 ctx L j τ p).card ≤ ∑ p : Fin L.count, (cand36 ctx L j τ p).card :=
        sum_le_sum_of_subset (subset_univ _)
    _ = (Finset.univ.biUnion (cand36 ctx L j τ)).card :=
        (Finset.card_biUnion (by simpa using dj)).symm
    _ ≤ (denseGroups L ctx.Δ).card := Finset.card_le_card fun g hg ↦ by
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hg
        exact (Finset.mem_inter.1 (own p hp)).2

@[expose] public noncomputable def denseRound38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (Ps : Finset (Fin L.count)) : ℕ :=
  ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
    denseCall38 ctx L u j t p g

public theorem sum3_split {ι κ γ : Type*} (S : Finset ι) (P : Finset κ) (G : ι → κ → Finset γ)
    (α β : ℕ) (W : ι → κ → γ → ℕ) :
    ∑ t ∈ S, ∑ p ∈ P, ∑ g ∈ G t p, (α + β * W t p g) =
      α * ∑ t ∈ S, ∑ p ∈ P, (G t p).card + β * ∑ t ∈ S, ∑ p ∈ P, ∑ g ∈ G t p, W t p g := by
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ ?_
  ring

public theorem denseRound38_le {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (Ps : Finset (Fin L.count)) :
    denseRound38 ctx L u j Ps ≤
      1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * (denseGroups L ctx.Δ).card * (n + 1)) +
        1008294 * (nsH38 n + 1) ^ 2 * (2 * ordinaryRuns36 ctx j u) := by
  set X := 1008294 * (nsH38 n + 1) ^ 2 with hXdef
  have step1 : denseRound38 ctx L u j Ps ≤ ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps,
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, (X * (n + 1) + X * (denseLA38 ctx L u j t p g +
        denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g)) := by
    unfold denseRound38
    refine sum_le_sum fun t _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun g _ ↦ ?_
    have := denseCall38_le_base ctx L u j t p g
    rw [denseBase38_split] at this
    exact this
  rw [sum3_split] at step1
  have hcount : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, (cand36 ctx L j ((t : ℕ) + 1) p).card ≤
      ctx.σ * (denseGroups L ctx.Δ).card := by
    calc _ ≤ ∑ _t ∈ posTypes38 ctx, (denseGroups L ctx.Δ).card :=
          sum_le_sum fun t _ ↦ sum_card_cand36_le ctx L hv j _ Ps
      _ = (posTypes38 ctx).card * (denseGroups L ctx.Δ).card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_posTypes38_le ctx)
  have hruns : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
      (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g) ≤
      2 * ordinaryRuns36 ctx j u := by
    refine le_trans ?_ (denseCharge38_le_ordinary ctx L u j Ps (denseGroups L ctx.Δ))
    unfold denseCharge38
    exact sum_le_sum fun t _ ↦ sum_le_sum fun p _ ↦ sum_le_sum_of_subset
      fun g hg ↦ (Finset.mem_inter.1 (cand36_sub_owned ctx L hv j _ p hg)).2
  have a1 := Nat.mul_le_mul_left (X * (n + 1)) hcount
  have a2 := Nat.mul_le_mul_left X hruns
  calc _ ≤ _ := step1
    _ ≤ X * (n + 1) * (ctx.σ * (denseGroups L ctx.Δ).card) + X * (2 * ordinaryRuns36 ctx j u) :=
        Nat.add_le_add a1 a2
    _ = _ := by ring

public theorem denseRound38_le_delta {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (hΔ : 0 < ctx.Δ) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (Ps : Finset (Fin L.count)) :
    denseRound38 ctx L u j Ps ≤
      1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * ctx.Δ ^ 2 * (n + 1) + 2 * ordinaryRuns36 ctx j u) := by
  have h := denseRound38_le ctx L hv u j Ps
  have hd := (card_denseGroups_lt L hΔ).le
  have : ctx.σ * (denseGroups L ctx.Δ).card * (n + 1) ≤ ctx.σ * ctx.Δ ^ 2 * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  have := Nat.mul_le_mul_left (1008294 * (nsH38 n + 1) ^ 2) this
  rw [mul_add]
  omega

public theorem sum_denseRound38_le {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (hΔ : 0 < ctx.Δ) (u : Draws33 ctx)
    (Ps : Finset (Fin L.count)) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then denseRound38 ctx L u j Ps else 0) ≤
      1008294 * (nsH38 n + 1) ^ 2 * (5 * ctx.Δ * (ctx.σ * ctx.Δ ^ 2 * (n + 1)) +
        2 * ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ordinaryRuns36 ctx j u else 0)) := by
  have hr : ctx.activeRounds ≤ ctx.rounds := by have := ctx.rounds_spec.2.2.1; omega
  have hA : ctx.activeRounds ≤ 5 * ctx.Δ := ctx.rounds_spec.2.2.2.1
  have pt : ∀ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then denseRound38 ctx L u j Ps else 0) ≤
        (if (j : ℕ) < ctx.activeRounds then
          1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * ctx.Δ ^ 2 * (n + 1)) else 0) +
        1008294 * (nsH38 n + 1) ^ 2 * 2 *
          (if (j : ℕ) < ctx.activeRounds then ordinaryRuns36 ctx j u else 0) := by
    intro j
    split_ifs
    · have := denseRound38_le_delta ctx L hv hΔ u j Ps
      rw [mul_add] at this
      rw [mul_assoc (1008294 * (nsH38 n + 1) ^ 2) 2]
      exact this
    · simp
  have hs := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin ctx.rounds))) ↦ pt j
  rw [sum_add_distrib, ← mul_sum,
    BeyondImp038Ledger.sum_fin_ite_eq_range ctx.rounds ctx.activeRounds hr
      (fun _ ↦ 1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * ctx.Δ ^ 2 * (n + 1))),
    sum_const, card_range, smul_eq_mul] at hs
  have hm := Nat.mul_le_mul_right (1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * ctx.Δ ^ 2 * (n + 1))) hA
  calc _ ≤ _ := hs
    _ ≤ 5 * ctx.Δ * (1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * ctx.Δ ^ 2 * (n + 1))) +
        1008294 * (nsH38 n + 1) ^ 2 * 2 * ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ordinaryRuns36 ctx j u else 0) :=
        Nat.add_le_add_right hm _
    _ = _ := by ring

end Sums

section Fit

public theorem denseRound38_le_det {point : Fin n → ℝ × ℝ} (K : RoundConsts74) (cg c : ℕ)
    (hcg : 403318 ≤ cg) (hc : 2 ≤ c) (ctx : Section74Context n) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (Ps : Finset (Fin L.count)) :
    denseRound38 ctx L u j Ps ≤
      roundDet37 K cg c ctx L j + 5 * round37Coef K cg c n * ordinaryRuns36 ctx j u := by
  have h := denseRound38_le ctx L hv u j Ps
  have hX : (nsH38 n + 1) ^ 2 ≤ (lg31 n + 1) ^ c := Nat.pow_le_pow_right (by omega) hc
  have k1 : 1008294 * (nsH38 n + 1) ^ 2 ≤ 3 * (cg * (lg31 n + 1) ^ c) :=
    calc 1008294 * (nsH38 n + 1) ^ 2 ≤ (3 * cg) * (lg31 n + 1) ^ c :=
          Nat.mul_le_mul (by omega) hX
      _ = _ := by ring
  have k2 : 1008294 * (nsH38 n + 1) ^ 2 * 2 ≤ 5 * round37Coef K cg c n := by
    have : 1008294 * (nsH38 n + 1) ^ 2 * 2 ≤ (5 * cg) * (lg31 n + 1) ^ c :=
      calc 1008294 * (nsH38 n + 1) ^ 2 * 2 = 2016588 * (nsH38 n + 1) ^ 2 := by ring
        _ ≤ (5 * cg) * (lg31 n + 1) ^ c := Nat.mul_le_mul (by omega) hX
    unfold round37Coef
    nlinarith
  have d1 : 1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * (denseGroups L ctx.Δ).card * (n + 1)) ≤
      (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ := by
    have u1 : 3 * ctx.σ * (cg * (lg31 n + 1) ^ c * (n + 1)) ≤ denseUnit37 K cg c ctx.σ n ctx.Δ := by
      unfold denseUnit37
      have := Nat.mul_le_mul_left (3 * ctx.σ) (Nat.le_add_right (cg * (lg31 n + 1) ^ c * (n + 1))
        (round37Coef K cg c n * n))
      exact this.trans (Nat.le_add_right _ _)
    calc 1008294 * (nsH38 n + 1) ^ 2 * (ctx.σ * (denseGroups L ctx.Δ).card * (n + 1))
          = (ctx.σ * (denseGroups L ctx.Δ).card * (n + 1)) * (1008294 * (nsH38 n + 1) ^ 2) := by
          ring
      _ ≤ (ctx.σ * (denseGroups L ctx.Δ).card * (n + 1)) * (3 * (cg * (lg31 n + 1) ^ c)) :=
          Nat.mul_le_mul_left _ k1
      _ = (denseGroups L ctx.Δ).card * (3 * ctx.σ * (cg * (lg31 n + 1) ^ c * (n + 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ u1
  have d2 : 1008294 * (nsH38 n + 1) ^ 2 * (2 * ordinaryRuns36 ctx j u) ≤
      5 * round37Coef K cg c n * ordinaryRuns36 ctx j u := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ k2
  have d3 : (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ ≤
      roundDet37 K cg c ctx L j := by
    unfold roundDet37
    exact Nat.le_add_left _ _
  omega

end Fit

section Potential

@[expose] public noncomputable def famPot38 (ctx : Section74Context n) (L : StaticData74 n)
    (F : CacheFamily38) : ℕ :=
  ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ q5PieceGroups L p, nsPot38 L p g (F t g).st

public theorem famPot38_mul (ctx : Section74Context n) (L : StaticData74 n) (F : CacheFamily38) :
    potCoef38 62640 1 n * famPot38 ctx L F =
      ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, pot38 L p t F := by
  unfold famPot38 pot38
  simp only [mul_sum]

@[expose] public def NonDenseIdle38 (ctx : Section74Context n) (L : StaticData74 n)
    (F : CacheFamily38) : Prop :=
  ∀ (t : Fin ctx.σ) (g : Fin L.G), ¬ DenseGrp L ctx.Δ g → (F t g).st = PState.empty

public theorem nonDenseIdle38_init (ctx : Section74Context n) (L : StaticData74 n) :
    NonDenseIdle38 ctx L CacheFamily38.init := fun _ _ _ ↦ rfl

public theorem nonDenseIdle38_step {ctx : Section74Context n} {L : StaticData74 n}
    {F F' : CacheFamily38} {t : Fin ctx.σ} {g : Fin L.G} (hg : DenseGrp L ctx.Δ g)
    (un : OtherNamespacesUnchanged38 F F' t g) (h : NonDenseIdle38 ctx L F) :
    NonDenseIdle38 ctx L F' := by
  intro t' g' hd
  have hne : ((t' : ℕ), (g' : ℕ)) ≠ ((t : ℕ), (g : ℕ)) := by
    intro e
    have : g' = g := Fin.ext (Prod.mk.inj e).2
    exact hd (this ▸ hg)
  rw [un _ _ hne]
  exact h t' g' hd

public theorem realEntries38_empty {V : Type*} [DecidableEq V] (rows : List V) :
    realEntries38 rows PState.empty = 0 := by
  simp [realEntries38, PState.empty]

public theorem famPot38_init (ctx : Section74Context n) (L : StaticData74 n) :
    famPot38 ctx L CacheFamily38.init = 0 := by
  unfold famPot38 nsPot38
  simp [CacheFamily38.init, realEntries38_empty]

public theorem famPot38_local {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point Δ') {F F' : CacheFamily38} {t : Fin ctx.σ}
    {p : Fin L.count} {g : Fin L.G} (hp : p ∈ selected35 ctx L) (own : g ∈ q5PieceGroups L p)
    (un : OtherNamespacesUnchanged38 F F' t g) :
    famPot38 ctx L F + nsPot38 L p g (F' t g).st =
      famPot38 ctx L F' + nsPot38 L p g (F t g).st := by
  unfold famPot38
  rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ _ (mem_univ t)]
  have eT : ∑ t' ∈ univ.erase t, ∑ p' ∈ selected35 ctx L, ∑ g' ∈ q5PieceGroups L p',
        nsPot38 L p' g' (F t' g').st =
      ∑ t' ∈ univ.erase t, ∑ p' ∈ selected35 ctx L, ∑ g' ∈ q5PieceGroups L p',
        nsPot38 L p' g' (F' t' g').st := by
    refine sum_congr rfl fun t' ht' ↦ sum_congr rfl fun p' _ ↦ sum_congr rfl fun g' _ ↦ ?_
    have hne : ((t' : ℕ), (g' : ℕ)) ≠ ((t : ℕ), (g : ℕ)) := by
      intro e
      exact (ne_of_mem_erase ht') (Fin.ext (Prod.mk.inj e).1)
    rw [un _ _ hne]
  rw [← add_sum_erase _ _ hp, ← add_sum_erase _ _ hp]
  have eP : ∑ p' ∈ (selected35 ctx L).erase p, ∑ g' ∈ q5PieceGroups L p',
        nsPot38 L p' g' (F t g').st =
      ∑ p' ∈ (selected35 ctx L).erase p, ∑ g' ∈ q5PieceGroups L p',
        nsPot38 L p' g' (F' t g').st := by
    refine sum_congr rfl fun p' hp' ↦ sum_congr rfl fun g' hg' ↦ ?_
    have hne : ((t : ℕ), (g' : ℕ)) ≠ ((t : ℕ), (g : ℕ)) := by
      intro e
      have eg : g' = g := Fin.ext (Prod.mk.inj e).2
      exact (ne_of_mem_erase hp') (q5_owner_unique38 hv own (eg ▸ hg'))
    rw [un _ _ hne]
  rw [← add_sum_erase _ _ own, ← add_sum_erase _ _ own]
  have eG : ∑ g' ∈ (q5PieceGroups L p).erase g, nsPot38 L p g' (F t g').st =
      ∑ g' ∈ (q5PieceGroups L p).erase g, nsPot38 L p g' (F' t g').st := by
    refine sum_congr rfl fun g' hg' ↦ ?_
    have hne : ((t : ℕ), (g' : ℕ)) ≠ ((t : ℕ), (g : ℕ)) := by
      intro e
      exact (ne_of_mem_erase hg') (Fin.ext (Prod.mk.inj e).2)
    rw [un _ _ hne]
  rw [eT, eP, eG]
  ring

public theorem famPot38_step {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point Δ') {F F' : CacheFamily38} {t : Fin ctx.σ}
    {p : Fin L.count} {g : Fin L.G} (hp : p ∈ selected35 ctx L) (own : g ∈ q5PieceGroups L p)
    (un : OtherNamespacesUnchanged38 F F' t g) {k b κ : ℕ}
    (h : k + κ * nsPot38 L p g (F t g).st ≤ b + κ * nsPot38 L p g (F' t g).st) :
    k + κ * famPot38 ctx L F ≤ b + κ * famPot38 ctx L F' := by
  have e := congrArg (κ * ·) (famPot38_local ctx L hv hp own un)
  simp only [mul_add] at e
  generalize κ * famPot38 ctx L F = x at e ⊢
  generalize κ * famPot38 ctx L F' = y at e ⊢
  generalize κ * nsPot38 L p g (F t g).st = e0 at e h
  generalize κ * nsPot38 L p g (F' t g).st = e1 at e h
  omega

public theorem dense_chain38 {point : Fin n → ℝ × ℝ} {Δ' : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point Δ') {m κ : ℕ} (F : ℕ → CacheFamily38)
    (k b : ℕ → ℕ) (tt : ℕ → Fin ctx.σ) (pp : ℕ → Fin L.count) (gg : ℕ → Fin L.G)
    (hp : ∀ i < m, pp i ∈ selected35 ctx L) (own : ∀ i < m, gg i ∈ q5PieceGroups L (pp i))
    (un : ∀ i < m, OtherNamespacesUnchanged38 (F i) (F (i + 1)) (tt i) (gg i))
    (hk : ∀ i < m, k i + κ * nsPot38 L (pp i) (gg i) (F i (tt i) (gg i)).st ≤
      b i + κ * nsPot38 L (pp i) (gg i) (F (i + 1) (tt i) (gg i)).st) :
    ∑ i ∈ range m, k i + κ * famPot38 ctx L (F 0) ≤
      ∑ i ∈ range m, b i + κ * famPot38 ctx L (F m) :=
  BeyondImp038Ledger.pot_telescope (Φ := fun i ↦ famPot38 ctx L (F i)) fun i hi ↦
    famPot38_step ctx L hv (hp i hi) (own i hi) (un i hi) (hk i hi)

public theorem famPot38_le_potMax38 (ctx : Section74Context n) (L : StaticData74 n) {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') (hΔ : 1 ≤ ctx.Δ) (hn8 : n ≤ ctx.Δ ^ 8) (F : CacheFamily38)
    (ghost : ∀ (t : Fin ctx.σ) (g : Fin L.G), DenseGrp L ctx.Δ g → NsGhostOK38 ctx L t g (F t g))
    (idle : NonDenseIdle38 ctx L F) :
    famPot38 ctx L F ≤ BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ := by
  classical
  let st : Fin ctx.σ → Fin L.count → Fin L.G → PState := fun t p g ↦
    if g ∈ q5PieceGroups L p ∧ DenseGrp L ctx.Δ g then (F t g).st else PState.empty
  have hg : ∀ t p g, Good (allowedCalls38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
      (groupRows L p g) (radii38 ctx) (pieceGround74 ctx L p)) (st t p g) := by
    intro t p g
    by_cases h : g ∈ q5PieceGroups L p ∧ DenseGrp L ctx.Δ g
    · simp only [st, h, and_self, ↓reduceIte]
      exact (ghost t g h.2).good p h.1
    · simp only [st, h, ↓reduceIte]
      exact PState.empty_good _
  have hok : ∀ t p g, ∀ c ∈ (st t p g).cache, NodeOK38 (Nat.clog 2 (n + 2)) c.h c.k := by
    intro t p g c hc
    by_cases h : g ∈ q5PieceGroups L p ∧ DenseGrp L ctx.Δ g
    · simp only [st, h, and_self, ↓reduceIte] at hc
      exact (ghost t g h.2).stok.2 c hc
    · simp only [st, h, ↓reduceIte] at hc
      simp [PState.empty] at hc
  have key := (namespaces_cache_le38 ctx hv hΔ hn8 (radii38 ctx) st hg hok).1
  refine le_trans ?_ key
  unfold famPot38
  refine sum_le_sum fun t _ ↦ sum_le_sum fun p _ ↦ ?_
  calc ∑ g ∈ q5PieceGroups L p, nsPot38 L p g (F t g).st
        = ∑ g ∈ q5PieceGroups L p, realEntries38 (groupRows L p g) (st t p g) := by
        refine sum_congr rfl fun g hg' ↦ ?_
        unfold nsPot38
        by_cases hd : DenseGrp L ctx.Δ g
        · simp only [st, hg', hd, and_self, ↓reduceIte]
        · simp only [st, hd, and_false, ↓reduceIte, idle t g hd]
    _ ≤ ∑ g ∈ denseGroups L ctx.Δ, realEntries38 (groupRows L p g) (st t p g) := by
        refine sum_le_sum_of_ne_zero fun g _ hne ↦ ?_
        by_contra hd
        apply hne
        have hd' : ¬ DenseGrp L ctx.Δ g := by
          simpa [denseGroups] using hd
        simp only [st, hd', and_false, ↓reduceIte]
        exact realEntries38_empty _

public theorem dense_run_total38 (ctx : Section74Context n) (L : StaticData74 n)
    (hv : L.Valid ctx.point ctx.Δ) (hΔ : 1 ≤ ctx.Δ) (hn8 : n ≤ ctx.Δ ^ 8) {m κ : ℕ}
    (F : ℕ → CacheFamily38) (k b : ℕ → ℕ) (tt : ℕ → Fin ctx.σ) (pp : ℕ → Fin L.count)
    (gg : ℕ → Fin L.G) (h0 : F 0 = CacheFamily38.init)
    (hp : ∀ i < m, pp i ∈ selected35 ctx L) (own : ∀ i < m, gg i ∈ q5PieceGroups L (pp i))
    (un : ∀ i < m, OtherNamespacesUnchanged38 (F i) (F (i + 1)) (tt i) (gg i))
    (hk : ∀ i < m, k i + κ * nsPot38 L (pp i) (gg i) (F i (tt i) (gg i)).st ≤
      b i + κ * nsPot38 L (pp i) (gg i) (F (i + 1) (tt i) (gg i)).st)
    (ghost : ∀ (t : Fin ctx.σ) (g : Fin L.G), DenseGrp L ctx.Δ g →
      NsGhostOK38 ctx L t g (F m t g))
    (idle : NonDenseIdle38 ctx L (F m)) :
    ∑ i ∈ range m, k i ≤ ∑ i ∈ range m, b i + κ * BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ := by
  have h := dense_chain38 ctx L hv F k b tt pp gg hp own un hk
  rw [h0, famPot38_init, mul_zero, add_zero] at h
  have hm := Nat.mul_le_mul_left κ (famPot38_le_potMax38 ctx L hv hΔ hn8 (F m) ghost idle)
  omega

end Potential

section Ledger

public abbrev Tab38 (ctx : Section74Context n) : Type :=
  Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool

public theorem denseBase38_le_call (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    denseBase38 1008190 ctx L u j t p g ≤ denseCall38 ctx L u j t p g := by
  unfold denseCall38; exact Nat.le_add_right _ _

public theorem uavg_ordinary_active38 (ctx : Section74Context n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then ordinaryRuns36 ctx j u else 0) : ℕ) : ℝ)) ≤
      ordinaryBound36 ctx.σ n ctx.Δ := by
  have hr : ctx.activeRounds ≤ ctx.rounds := by have := ctx.rounds_spec.2.2.1; omega
  have hA : ctx.activeRounds ≤ 5 * ctx.Δ + 1 := by have := ctx.rounds_spec.2.2.2.1; omega
  have e : ∀ u : Draws33 ctx, ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then ordinaryRuns36 ctx j u else 0) : ℕ) : ℝ) =
      ∑ j : Fin ctx.activeRounds, (ordinaryRuns36 ctx j u : ℝ) := by
    intro u
    rw [BeyondImp038Ledger.sum_fin_ite_eq_range ctx.rounds ctx.activeRounds hr
      (fun i ↦ ordinaryRuns36 ctx i u),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ ordinaryRuns36 ctx i u)]
    push_cast
    rfl
  simp only [e]
  exact uavg_ordinaryRuns36_le ctx hn hΔ hA

public theorem ordinaryBound36_le_runsBound38 (σ n D : ℕ) :
    ordinaryBound36 σ n D ≤ BeyondImp038Ledger.runsBound38 σ n D := by
  have l0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have b0 : 0 ≤ (2250 * (BeyondImp036Anchor.anchorConst 81 : ℝ) + 230544) * n *
      ((D : ℝ) + 1) ^ 7 * Real.log ((n : ℝ) + 2) :=
    mul_nonneg (by positivity) l0
  have c0 : 0 ≤ 1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D :=
    div_nonneg (mul_nonneg (by positivity) l0) (Nat.cast_nonneg _)
  have h0 : 0 ≤ BeyondImp038Ledger.hRunsBound38 σ n D := by
    unfold BeyondImp038Ledger.hRunsBound38
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg b0 c0)
  unfold BeyondImp038Ledger.runsBound38
  linarith

public theorem ld38_dense_only_le (K : RoundConsts74) (cg c cp a : ℕ) (hcg : 403318 ≤ cg)
    (hc : 2 ≤ c) (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid ctx.point ctx.Δ)
    (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    (Ps : Finset (Fin L.count)) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then denseRound38 ctx L u j Ps else 0) : ℕ) : ℝ)) ≤
      BeyondImp038Ledger.ledgerBound38 K cg c cp a ctx L :=
  BeyondImp038Ledger.ld38_ledger_le K cg c cp a ctx L hn hΔ hB
    (fun _ u j ↦ denseRound38 ctx L u j Ps) (fun _ u j ↦ denseRound38 ctx L u j Ps)
    (fun _ u j ↦ ordinaryRuns36 ctx j u) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.zero_le _)
    (fun _ u j _ ↦ denseRound38_le_det K cg c hcg hc ctx L hv u j Ps)
    (fun _ ↦ (uavg_ordinary_active38 ctx hn hΔ).trans (ordinaryBound36_le_runsBound38 _ _ _))
    (fun _ ↦ false)

public theorem ld38_dense_ledger_le (K : RoundConsts74) (cg c cp a : ℕ) (hcg : 403318 ≤ cg)
    (hc : 2 ≤ c) (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid ctx.point ctx.Δ)
    (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    (Ps : Finset (Fin L.count)) (ch rest ru : Tab38 ctx → Draws33 ctx → Fin ctx.rounds → ℕ)
    (Φ : Tab38 ctx → Draws33 ctx → ℕ → ℕ)
    (hstep : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      ch t u j + BeyondImp038Ledger.potCoef38 cp a n * Φ t u j ≤
        rest t u j + denseRound38 ctx L u j Ps + BeyondImp038Ledger.potCoef38 cp a n * Φ t u (j + 1))
    (hΦ0 : ∀ t u, Φ t u 0 = 0)
    (hΦ : ∀ t u, Φ t u ctx.activeRounds ≤ BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ)
    (hbase : ∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
      rest t u j ≤ roundDet37 K cg c ctx L j + 5 * round37Coef K cg c n * ru t u j)
    (hruns : ∀ t, uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ru t u j else 0) : ℕ) : ℝ)) ≤
      BeyondImp038Ledger.runsBound38 ctx.σ n ctx.Δ)
    (t : Tab38 ctx) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
      2 * BeyondImp038Ledger.ledgerBound38 K cg c cp a ctx L +
        ((BeyondImp038Ledger.potCoef38 cp a n * BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ : ℕ) : ℝ) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hAr : ctx.activeRounds ≤ ctx.rounds := by have := ctx.rounds_spec.2.2.1; omega
  have h1 := BeyondImp038Ledger.ld38_ledger_le K cg c cp a ctx L hn hΔ hB rest rest ru
    (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.zero_le _) hbase hruns t
  have h2 := ld38_dense_only_le K cg c cp a hcg hc ctx L hv hn hΔ hB Ps
  have hb : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      rest t u j + denseRound38 ctx L u j Ps else 0) : ℕ) : ℝ)) ≤
      2 * BeyondImp038Ledger.ledgerBound38 K cg c cp a ctx L := by
    have e : ∀ u : Draws33 ctx, ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        rest t u j + denseRound38 ctx L u j Ps else 0) : ℕ) : ℝ) =
        ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then rest t u j else 0) : ℕ) : ℝ) +
        ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then denseRound38 ctx L u j Ps else 0) : ℕ) : ℝ) := by
      intro u
      rw [← Nat.cast_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    simp only [e]
    rw [uavg_add]
    linarith
  have hpot := BeyondImp038Ledger.pot_expected_le hAr (ch t)
    (fun u j ↦ rest t u j + denseRound38 ctx L u j Ps) (Φ t) (hstep t) (hΦ0 t) (hΦ t) hb
  refine hpot.trans (le_of_eq ?_)
  push_cast
  rfl

public theorem famPot38_ledger_premises (ctx : Section74Context n) (L : StaticData74 n)
    (hv : L.Valid ctx.point ctx.Δ) (hΔ : 1 ≤ ctx.Δ) (hn8 : n ≤ ctx.Δ ^ 8)
    (Fam : Tab38 ctx → Draws33 ctx → ℕ → CacheFamily38)
    (h0 : ∀ t u, Fam t u 0 = CacheFamily38.init)
    (ghost : ∀ t u (s : Fin ctx.σ) (g : Fin L.G), DenseGrp L ctx.Δ g →
      NsGhostOK38 ctx L s g (Fam t u ctx.activeRounds s g))
    (idle : ∀ t u, NonDenseIdle38 ctx L (Fam t u ctx.activeRounds)) :
    (∀ t u, famPot38 ctx L (Fam t u 0) = 0) ∧
      (∀ t u, famPot38 ctx L (Fam t u ctx.activeRounds) ≤
        BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ) :=
  ⟨fun t u ↦ by rw [h0]; exact famPot38_init ctx L,
    fun t u ↦ famPot38_le_potMax38 ctx L hv hΔ hn8 _ (ghost t u) (idle t u)⟩

public theorem as38_dense_expected_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cg c cp a : ℕ)
    (hcg : 403318 ≤ cg) (hc : 2 ≤ c) {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p38Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ →
      ∀ (Ps : Finset (Fin L.count)) (ch rest ru : Tab38 ctx → Draws33 ctx → Fin ctx.rounds → ℕ)
        (Φ : Tab38 ctx → Draws33 ctx → ℕ → ℕ),
      (∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
        ch t u j + BeyondImp038Ledger.potCoef38 cp a n * Φ t u j ≤
          rest t u j + denseRound38 ctx L u j Ps +
            BeyondImp038Ledger.potCoef38 cp a n * Φ t u (j + 1)) →
      (∀ t u, Φ t u 0 = 0) →
      (∀ t u, Φ t u ctx.activeRounds ≤ BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ) →
      (∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
        rest t u j ≤ roundDet37 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c ctx L j +
          5 * round37Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg c n * ru t u j) →
      (∀ t, uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ru t u j else 0) : ℕ) : ℝ)) ≤
          BeyondImp038Ledger.runsBound38 ctx.σ n ctx.Δ) →
      ∀ t : Tab38 ctx,
      uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
        Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨Cl, hCl, h⟩ := BeyondImp038Ledger.as38_ledger_asymptotic hε cB cU cg c cp a hC hC1
  obtain ⟨CΛ, hCΛ, habs⟩ := BeyondImp038Ledger.as38_absorb hε (a + 2)
  have hP0 := BeyondImp038Ledger.as38PotC_nonneg cp a
  refine ⟨2 * Cl + BeyondImp038Ledger.as38PotC cp a * CΛ, by positivity,
    fun ε' h0 h1 n hn ctx L hσ hΔ hB hv Ps ch rest ru Φ hstep hΦ0 hΦ hbase hruns t ↦ ?_⟩
  have hΔ1 : 1 ≤ ctx.Δ := hΔ ▸ p38Delta_pos hn
  have hw := ld38_dense_ledger_le _ cg c cp a hcg hc ctx L hv (by omega) hΔ1 hB Ps ch rest ru Φ
    hstep hΦ0 hΦ hbase hruns t
  have h2 := h ε' h0 h1 n hn ctx L hσ hΔ hB
  have hp := BeyondImp038Ledger.as38_pot_le cp a h0 hn hΔ
  rw [← hσ] at hp
  have hq := mul_le_mul_of_nonneg_left (habs n hn ε' h0 h1) hP0
  linarith

end Ledger

#print axioms denseCall38_le_base
#print axioms denseRound38_le
#print axioms denseRound38_le_delta
#print axioms sum_denseRound38_le
#print axioms denseRound38_le_det
#print axioms famPot38_mul
#print axioms famPot38_init
#print axioms famPot38_local
#print axioms famPot38_step
#print axioms dense_chain38
#print axioms famPot38_le_potMax38
#print axioms dense_run_total38
#print axioms nonDenseIdle38_step
#print axioms uavg_ordinary_active38
#print axioms ld38_dense_only_le
#print axioms ld38_dense_ledger_le
#print axioms famPot38_ledger_premises
#print axioms as38_dense_expected_asymptotic
#print axioms potCoef38_eq_ledger

end BeyondImp038CostSum
