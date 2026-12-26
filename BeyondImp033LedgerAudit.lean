module

public import BeyondImp033ChargeAudit
public import Imp13ProdAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Ledger

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Charge BeyondImp033Bridge
  BeyondImp033Expect BeyondImp033Route BeyondImp033Q5 BeyondImp033Conv BeyondImp033Layout BeyondImp033Ord MeasureTheory UDG UDG.Ram UDG.Spec
  ProbabilityTheory
open scoped ENNReal

section Families

variable {M : Type*} [AddCommMonoid M]

@[expose] public def typeFamSum33 (t : ℕ) (g : RoundRowFamily → M) : M :=
  g .previousFull +
    if 0 < t then
      g (.cumulative (t + 1 - 1)) + g (.typed (t + 1)) + g (.cumulative (t + 1 - 1)) +
        g (.typed (t + 1)) + g (.cumulative (t + 1))
    else g (.typed (t + 1))

@[expose] public def callFamSum33 (σ : ℕ) (g : RoundRowFamily → M) : M :=
  ∑ t : Fin σ, typeFamSum33 (t : ℕ) g + g .previousFull

@[expose] public def Sched33 (σ : ℕ) (f : RoundRowFamily) : Prop :=
  f = .previousFull ∨ ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (f = .typed t ∨ f = .cumulative t)

public theorem callFamSum33_map {N : Type*} [AddCommMonoid N] (φ : M →+ N) (σ : ℕ)
    (g : RoundRowFamily → M) : φ (callFamSum33 σ g) = callFamSum33 σ (fun f ↦ φ (g f)) := by
  unfold callFamSum33 typeFamSum33
  simp only [map_add, map_sum]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp [map_add]

public theorem callFamSum33_sum {ι : Type*} (s : Finset ι) (σ : ℕ)
    (g : ι → RoundRowFamily → M) :
    ∑ i ∈ s, callFamSum33 σ (g i) = callFamSum33 σ (fun f ↦ ∑ i ∈ s, g i f) := by
  unfold callFamSum33 typeFamSum33
  rw [sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp [sum_add_distrib]

public theorem piece33Calls_fam {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (g : RoundRowFamily → ℕ) :
    piece33Calls ctx L u j p (fun f _ _ _ ↦ g f) = callFamSum33 ctx.σ g := rfl

public theorem callFamSum33_le (σ : ℕ) {g g' : RoundRowFamily → ℝ≥0∞}
    (h : ∀ f, Sched33 σ f → g f ≤ g' f) : callFamSum33 σ g ≤ callFamSum33 σ g' := by
  have h0 : Sched33 σ .previousFull := Or.inl rfl
  unfold callFamSum33
  refine add_le_add (sum_le_sum fun t _ ↦ ?_) (h _ h0)
  have ht := t.isLt
  have hT : Sched33 σ (.typed ((t : ℕ) + 1)) := Or.inr ⟨(t : ℕ) + 1, by omega, by omega, Or.inl rfl⟩
  have hC : Sched33 σ (.cumulative ((t : ℕ) + 1)) :=
    Or.inr ⟨(t : ℕ) + 1, by omega, by omega, Or.inr rfl⟩
  unfold typeFamSum33
  split_ifs with hp
  · have hC' : Sched33 σ (.cumulative ((t : ℕ) + 1 - 1)) :=
      Or.inr ⟨(t : ℕ) + 1 - 1, by omega, by omega, Or.inr rfl⟩
    gcongr
    all_goals first | exact h _ h0 | exact h _ hT | exact h _ hC | exact h _ hC'
  · exact add_le_add (h _ h0) (h _ hT)

public theorem callFamSum33_const (σ : ℕ) (c : ℝ≥0∞) :
    callFamSum33 σ (fun _ ↦ c) = (piece33CallCount σ : ℝ≥0∞) * c := by
  unfold callFamSum33 typeFamSum33 piece33CallCount type33CallCount
  push_cast
  rw [add_mul, one_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

public theorem piece33Calls_le_of_sub {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    {c c' : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ}
    (h : ∀ f I so ta, I ⊆ L.piece p → c f I so ta ≤ c' f I so ta) :
    piece33Calls ctx L u j p c ≤ piece33Calls ctx L u j p c' := by
  have hR : ∀ τ cl, routeSet33 ctx L j τ p cl ⊆ L.piece p := fun τ cl ↦
    (filter_subset _ _).trans sdiff_subset
  have hT : ∀ τ, typedMembers33 ctx L τ p ⊆ L.piece p := fun τ ↦ filter_subset _ _
  unfold piece33Calls
  refine add_le_add (sum_le_sum fun t _ ↦ ?_) (h _ _ _ _ inter_subset_left)
  unfold type33Calls
  split_ifs
  · exact add_le_add (h _ _ _ _ (hT _)) (add_le_add (add_le_add (add_le_add (add_le_add
      (h _ _ _ _ (hR _ _)) (h _ _ _ _ (hR _ _))) (h _ _ _ _ (hR _ _))) (h _ _ _ _ (hR _ _)))
      (h _ _ _ _ (hR _ _)))
  · exact add_le_add (h _ _ _ _ (hT _)) (h _ _ _ _ sdiff_subset)

end Families

section Round

variable {n : ℕ}

@[expose] public noncomputable def viewsTab33 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  ∑ f ∈ roundFams31 ctx, (famZ31 ctx raw j f + repQ31 ctx raw j f) +
    (famZ31 ctx raw j (.cumulative ctx.σ) + repQ31 ctx raw j (.cumulative ctx.σ))

@[expose] public def views33Det (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n) (j : ℕ) : ℕ :=
  views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) +
    viewsUnit31 T cg n * ((roundFams31 ctx).card + 1) + cg * (n + 1) + cg * (ctx.σ + 1)

public theorem views33Charge_eq (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) :
    views33Charge T cg ctx raw j =
      views33Det T cg ctx j + viewsUnit31 T cg n * viewsTab33 ctx raw j := by
  have e : ∀ Z q, repCharge31 T cg n Z q = viewsUnit31 T cg n * (Z + q) + viewsUnit31 T cg n := by
    intro Z q; unfold repCharge31 viewsUnit31; ring
  unfold views33Charge views33Det viewsTab33
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  ring

@[expose] public noncomputable def excFam33 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, ∑ v ∈ L.piece P, excCount33 ctx L raw j P f v

@[expose] public noncomputable def roundTab33 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  round33Coef K cg n * (n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
      callFamSum33 ctx.σ (excFam33 ctx L raw j)) +
    viewsUnit31 K.T cg n * viewsTab33 ctx raw j

@[expose] public noncomputable def roundDet33 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  round33Det K cg ctx L j + round33Coef K cg n * (bdUpdates31 ctx L j +
      piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card) +
    views33Det K.T cg ctx j

public theorem sum_calls_q_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ largePieces74 ctx L,
        piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) ≤
      n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
  calc _ ≤ ∑ P ∈ largePieces74 ctx L,
        (L.piece P).card * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
        refine sum_le_sum fun P _ ↦ ?_
        calc _ ≤ piece33Calls ctx L u j P
              (fun f _ _ _ ↦ (L.piece P).card * repQ31 ctx raw j f) :=
              piece33Calls_le_of_sub ctx L u j P fun f I _ _ hI ↦
                Nat.mul_le_mul_right _ (card_le_card hI)
          _ = callFamSum33 ctx.σ (fun f ↦ (L.piece P).card * repQ31 ctx raw j f) :=
              piece33Calls_fam ctx L u j P _
          _ = _ := (callFamSum33_map (AddMonoidHom.mulLeft (L.piece P).card) ctx.σ _).symm
    _ = (∑ P ∈ largePieces74 ctx L, (L.piece P).card) *
          callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (as31_sum_piece_card_le L _)

public theorem sum_calls_exc_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ largePieces74 ctx L,
        piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) ≤
      callFamSum33 ctx.σ (excFam33 ctx L raw j) := by
  calc _ ≤ ∑ P ∈ largePieces74 ctx L,
        callFamSum33 ctx.σ (fun f ↦ ∑ v ∈ L.piece P, excCount33 ctx L raw j P f v) :=
        sum_le_sum fun P _ ↦ (piece33Calls_le_of_sub ctx L u j P fun f I _ _ hI ↦
          sum_le_sum_of_subset hI).trans_eq (piece33Calls_fam ctx L u j P _)
    _ = _ := callFamSum33_sum _ _ _

public theorem round33Charge_le_split (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round33Charge K cg ctx L raw u j ≤
      roundDet33 K cg ctx L j + 5 * round33Coef K cg n * runs33 ctx j u +
        roundTab33 K cg ctx L raw j := by
  have h := round33Charge_le_runs33 K cg ctx L raw u j
  have hq := sum_calls_q_le ctx L raw u j
  have he := sum_calls_exc_le ctx L raw u j
  rw [views33Charge_eq] at h
  calc _ ≤ _ := h
    _ ≤ round33Coef K cg n * (5 * runs33 ctx j u + bdUpdates31 ctx L j +
            piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card +
            n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
            callFamSum33 ctx.σ (excFam33 ctx L raw j)) +
          round33Det K cg ctx L j +
          (views33Det K.T cg ctx j + viewsUnit31 K.T cg n * viewsTab33 ctx raw j) := by
        gcongr
    _ = _ := by unfold roundDet33 roundTab33; ring

end Round

section TableExp

variable {m r N : ℕ}

@[expose] public noncomputable def tableExpHom (m r N : ℕ) :
    ((Fin N → Bool) → ℝ≥0∞) →+ ℝ≥0∞ where
  toFun := tableExp m r N
  map_zero' := by unfold tableExp; simp
  map_add' f g := by unfold tableExp; simp only [Pi.add_apply, mul_add, sum_add_distrib]

public theorem tableExp_add' (f g : (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N (fun t ↦ f t + g t) = tableExp m r N f + tableExp m r N g :=
  map_add (tableExpHom m r N) f g

public theorem tableExp_const_mul (a : ℝ≥0∞) (f : (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N (fun t ↦ a * f t) = a * tableExp m r N f := by
  unfold tableExp
  rw [mul_sum]
  exact sum_congr rfl fun t _ ↦ by ring

public theorem tableExp_callFamSum33 (σ : ℕ) (G : RoundRowFamily → (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N (fun t ↦ callFamSum33 σ (fun f ↦ G f t)) =
      callFamSum33 σ (fun f ↦ tableExp m r N (G f)) := by
  have e : (fun t ↦ callFamSum33 σ (fun f ↦ G f t)) = callFamSum33 σ G := by
    funext t
    exact (callFamSum33_map (Pi.evalAddMonoidHom (fun _ : Fin N → Bool ↦ ℝ≥0∞) t) σ G).symm
  rw [e]
  exact callFamSum33_map (tableExpHom m r N) σ G

public theorem callFamSum33_cast (σ : ℕ) (g : RoundRowFamily → ℕ) :
    ((callFamSum33 σ g : ℕ) : ℝ≥0∞) = callFamSum33 σ (fun f ↦ (g f : ℝ≥0∞)) :=
  callFamSum33_map (Nat.castAddMonoidHom ℝ≥0∞) σ g

public theorem natCast_mul_ofReal (a : ℕ) (x : ℝ) :
    (a : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (a * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end TableExp

section TableRound

variable {n : ℕ}

public theorem tableExp_excFam33_le (ctx : Section74Context n) (L : StaticData74 n) {r : ℕ}
    (hn : 0 < n) (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) {f : RoundRowFamily}
    (hf : Sched33 ctx.σ f) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (excFam33 ctx L t j f : ℝ≥0∞)) ≤ ENNReal.ofReal (excBudget n r) := by
  obtain ⟨s, hs⟩ := exists_slotFamily ctx.σ f hf
  have := isProbabilityMeasure_fairTape
  have key := lintegral_sum_exc_le (μ := fairTape)
    (raw := fun (k : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n))) ω ↦ bernOutcome n r (k : ℕ) ω)
    (iIndepFun_bernOutcome n r _) (fun k ↦ measurable_bernOutcome _ _ _) (r : ℝ)
    (by exact_mod_cast rpos) (by exact_mod_cast le) (fun k ↦ fairTape_bernOutcome_false hn le _)
    ctx.point ctx.kind (ctx.radius j) f (ordChoices (⟨0, hn⟩ : Fin n)) j (largePieces74 ctx L)
    (fun P ↦ callRows33 s (L.piece P)) (pieceGround74 ctx L) (fun P _ ↦ callRows33_sub hs _)
    (callRows33_disjoint s L _ _ fun P _ ↦ subset_rfl)
  rw [tableExp_eq_lintegral]
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) key
  simp only [excFam33, sum_excCount33_eq ctx L hn _ j _ hs, Nat.cast_sum]
  rfl

@[expose] public noncomputable def roundTabBound33 (K : RoundConsts74) (cg σ n : ℕ) (r : ℝ) :
    ℝ :=
  (round33Coef K cg n : ℝ) * ((n : ℝ) * ((piece33CallCount σ : ℝ) * (5 * (r + 4) ^ 4)) +
      (piece33CallCount σ : ℝ) * excBudget n r) +
    (viewsUnit31 K.T cg n : ℝ) * ((3 * σ + 2) * (r + 5 * (r + 4) ^ 4))

public theorem roundTabBound33_nonneg (K : RoundConsts74) (cg σ : ℕ) (hn : 0 < n) {r : ℝ}
    (rpos : 0 < r) : 0 ≤ roundTabBound33 K cg σ n r := by
  have hJ := excBudget_nonneg (n := n) hn rpos
  unfold roundTabBound33
  have : 0 ≤ (piece33CallCount σ : ℝ) * excBudget n r := mul_nonneg (Nat.cast_nonneg _) hJ
  positivity

public theorem tableExp_roundTab33_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) {r : ℕ} (hn : 0 < n) (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (roundTab33 K cg ctx L t j : ℝ≥0∞)) ≤
      ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) := by
  set N := ctx.rounds * ((2 * ctx.σ + 1) * n)
  set C := piece33CallCount ctx.σ
  set Q : ℝ := 5 * ((r : ℝ) + 4) ^ 4
  set J := excBudget n (r : ℝ)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hQ0 : 0 ≤ Q := by positivity
  have hJ0 : 0 ≤ J := excBudget_nonneg hn (by exact_mod_cast rpos)
  have hA : tableExp n r N (fun t ↦ callFamSum33 ctx.σ (fun f ↦ (repQ31 ctx t j f : ℝ≥0∞))) ≤
      ENNReal.ofReal (C * Q) := by
    rw [tableExp_callFamSum33 ctx.σ (fun f t ↦ (repQ31 ctx t j f : ℝ≥0∞))]
    calc _ ≤ callFamSum33 ctx.σ (fun _ ↦ ENNReal.ofReal Q) :=
          callFamSum33_le _ fun f _ ↦ pd31_tableExp_repQ31_le ctx hn rpos le j f
      _ = _ := by rw [callFamSum33_const, natCast_mul_ofReal]
  have hB : tableExp n r N
      (fun t ↦ callFamSum33 ctx.σ (fun f ↦ (excFam33 ctx L t j f : ℝ≥0∞))) ≤
      ENNReal.ofReal (C * J) := by
    rw [tableExp_callFamSum33 ctx.σ (fun f t ↦ (excFam33 ctx L t j f : ℝ≥0∞))]
    calc _ ≤ callFamSum33 ctx.σ (fun _ ↦ ENNReal.ofReal J) :=
          callFamSum33_le _ fun f hf ↦ tableExp_excFam33_le ctx L hn rpos le j hf
      _ = _ := by rw [callFamSum33_const, natCast_mul_ofReal]
  have hpair : ∀ f, tableExp n r N
      (fun t ↦ ((famZ31 ctx t j f + repQ31 ctx t j f : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((r : ℝ) + Q) := by
    intro f
    simp only [Nat.cast_add]
    rw [tableExp_add', ENNReal.ofReal_add hr0 hQ0]
    exact add_le_add (pd31_tableExp_famZ31_le ctx hn le j f)
      (pd31_tableExp_repQ31_le ctx hn rpos le j f)
  have hV : tableExp n r N (fun t ↦ (viewsTab33 ctx t j : ℝ≥0∞)) ≤
      ENNReal.ofReal ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
    have e : (fun t ↦ (viewsTab33 ctx t j : ℝ≥0∞)) = fun t ↦
        ∑ f ∈ roundFams31 ctx, ((famZ31 ctx t j f + repQ31 ctx t j f : ℕ) : ℝ≥0∞) +
          ((famZ31 ctx t j (.cumulative ctx.σ) + repQ31 ctx t j (.cumulative ctx.σ) : ℕ) :
            ℝ≥0∞) := by
      funext t
      unfold viewsTab33
      rw [Nat.cast_add, Nat.cast_sum]
    have hc : (((roundFams31 ctx).card : ℝ≥0∞) + 1) ≤ ((3 * ctx.σ + 2 : ℕ) : ℝ≥0∞) := by
      have := as31_card_roundFams_le ctx
      exact_mod_cast (by omega : (roundFams31 ctx).card + 1 ≤ 3 * ctx.σ + 2)
    rw [e, tableExp_add', tableExp_sum]
    calc _ ≤ ∑ _f ∈ roundFams31 ctx, ENNReal.ofReal ((r : ℝ) + Q) +
          ENNReal.ofReal ((r : ℝ) + Q) := add_le_add (sum_le_sum fun f _ ↦ hpair f) (hpair _)
      _ = (((roundFams31 ctx).card : ℝ≥0∞) + 1) * ENNReal.ofReal ((r : ℝ) + Q) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((3 * ctx.σ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((r : ℝ) + Q) := mul_le_mul_left hc _
      _ = _ := by rw [natCast_mul_ofReal]; push_cast; ring_nf
  have e : (fun t ↦ (roundTab33 K cg ctx L t j : ℝ≥0∞)) = fun t ↦
      (round33Coef K cg n : ℝ≥0∞) *
          ((n : ℝ≥0∞) * callFamSum33 ctx.σ (fun f ↦ (repQ31 ctx t j f : ℝ≥0∞)) +
            callFamSum33 ctx.σ (fun f ↦ (excFam33 ctx L t j f : ℝ≥0∞))) +
        (viewsUnit31 K.T cg n : ℝ≥0∞) * (viewsTab33 ctx t j : ℝ≥0∞) := by
    funext t
    unfold roundTab33
    push_cast
    rw [callFamSum33_cast, callFamSum33_cast]
  rw [e, tableExp_add', tableExp_const_mul, tableExp_const_mul, tableExp_add',
    tableExp_const_mul]
  have h1 : (0 : ℝ) ≤ (n : ℝ) * (C * Q) := by positivity
  have h2 : (0 : ℝ) ≤ C * J := mul_nonneg (Nat.cast_nonneg _) hJ0
  have h3 : (0 : ℝ) ≤ (round33Coef K cg n : ℝ) * ((n : ℝ) * (C * Q) + C * J) := by positivity
  have h4 : (0 : ℝ) ≤ (viewsUnit31 K.T cg n : ℝ) * ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
    positivity
  calc _ ≤ (round33Coef K cg n : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (C * Q) +
          ENNReal.ofReal (C * J)) +
        (viewsUnit31 K.T cg n : ℝ≥0∞) * ENNReal.ofReal ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
        gcongr
    _ = _ := by
        rw [natCast_mul_ofReal n, ← ENNReal.ofReal_add h1 h2, natCast_mul_ofReal,
          natCast_mul_ofReal, ← ENNReal.ofReal_add h3 h4]
        rfl

end TableRound

section Runs

variable {n : ℕ}

@[expose] public noncomputable def runsBound33 (σ n Δ : ℕ) : ℝ :=
  2 * 10 ^ 18 * (σ + 1) * Real.log ((n : ℝ) + 2) *
    ((n : ℝ) * ((Δ : ℝ) + 1) ^ 13 + (n : ℝ) ^ 2 * ((Nat.log 2 (Δ ^ 2) : ℝ) + 1) / ((Δ : ℝ) + 1))

public theorem runsBound33_nonneg (σ n Δ : ℕ) : 0 ≤ runsBound33 σ n Δ := by
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h : 0 ≤ (n : ℝ) * ((Δ : ℝ) + 1) ^ 13 +
      (n : ℝ) ^ 2 * ((Nat.log 2 (Δ ^ 2) : ℝ) + 1) / ((Δ : ℝ) + 1) := by positivity
  unfold runsBound33
  exact mul_nonneg (mul_nonneg (by positivity) hl) h

public theorem uavg_activeRuns33_le (ctx : Section74Context n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) : ℕ) : ℝ)) ≤
      runsBound33 ctx.σ n ctx.Δ := by
  have hK0 : ctx.Δ ^ 2 ≠ 0 := by positivity
  have key := runs33_expect ctx (K := ctx.Δ ^ 2) (m := ctx.activeRounds) (D := ctx.Δ)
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
  unfold runsBound33
  field_simp

end Runs

section Loop

variable {n : ℕ}

public theorem ld33_expected_loop_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) {r : ℕ} (rpos : 0 < r) (le : r ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round33Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundDet33 K cg ctx L j else 0) : ℕ) : ℝ) +
        5 * (round33Coef K cg n : ℝ) * runsBound33 ctx.σ n ctx.Δ +
        (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have mono : ∀ (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx),
      ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round33Charge K cg ctx L t u j else 0) ≤
        ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundDet33 K cg ctx L j else 0) +
          5 * round33Coef K cg n * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) +
          1 * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundTab33 K cg ctx L t j else 0) := by
    intro t u
    rw [one_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact round33Charge_le_split K cg ctx L t u j
    · simp
  show tableExp n r _ _ ≤ _
  refine (tableExp_mono fun t ↦ ENNReal.ofReal_le_ofReal (uavg_mono fun u ↦
    (Nat.cast_le (α := ℝ)).mpr (mono t u))).trans ?_
  have X0 := runsBound33_nonneg ctx.σ n ctx.Δ
  have Y0 : 0 ≤ (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r :=
    mul_nonneg (Nat.cast_nonneg _) (roundTabBound33_nonneg K cg ctx.σ hn (by exact_mod_cast rpos))
  have hX : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun _ ↦ ENNReal.ofReal
      (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (runsBound33 ctx.σ n ctx.Δ) := by
    rw [tableExp_const]
    exact ENNReal.ofReal_le_ofReal (uavg_activeRuns33_le ctx hn hΔ)
  have hY : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab33 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
    have e : (fun t ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then roundTab33 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) =
        fun t ↦ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          (roundTab33 K cg ctx L t j : ℝ≥0∞) else 0) := by
      funext t
      rw [Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [e, tableExp_sum]
    calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) else 0) := by
          refine sum_le_sum fun j _ ↦ ?_
          by_cases h : (j : ℕ) < ctx.activeRounds
          · simp only [h, ↓reduceIte]
            exact tableExp_roundTab33_le K cg ctx L hn rpos le j
          · simp [h, tableExp]
      _ ≤ (ctx.activeRounds : ℝ≥0∞) * ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) :=
          pd31_count_le _ _ _
      _ = _ := natCast_mul_ofReal _ _
  refine (pd31_tableExp_affine_le n r _ _ (5 * round33Coef K cg n) 1
    (fun _ u ↦ ∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0))
    (fun t ↦ ∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab33 K cg ctx L t j else 0)) X0 Y0 hX hY).trans
    (le_of_eq ?_)
  push_cast
  ring_nf

end Loop

section Explicit

variable {n : ℕ}

@[expose] public noncomputable def detRoundNat33 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
      (largePieces74 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) +
    ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg + (largePieces74 ctx L).card * K.c5) +
    round33Coef K cg n *
      (piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card) +
    ((3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) + viewsUnit31 K.T cg n * (3 * ctx.σ + 2) +
      cg * (n + 1) + cg * (ctx.σ + 1))

public theorem roundDet33_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) :
    roundDet33 K cg ctx L j ≤
      detRoundNat33 K cg ctx L + (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates31 ctx L j := by
  have hv : views33Det K.T cg ctx j ≤ (3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) +
      viewsUnit31 K.T cg n * (3 * ctx.σ + 2) + cg * (n + 1) + cg * (ctx.σ + 1) := by
    have hc := as31_card_roundFams_le ctx
    have ho : views33OrderCount ctx.σ j ≤ 3 * ctx.σ + 1 := by
      unfold views33OrderCount; split_ifs <;> omega
    have hc2 : (roundFams31 ctx).card + 1 ≤ 3 * ctx.σ + 2 := by omega
    unfold views33Det
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ho)
      (Nat.mul_le_mul_left _ hc2)) le_rfl) le_rfl
  have hg := as31_geoFix_le K ctx L
  calc roundDet33 K cg ctx L j =
        cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
          (largePieces74 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) + geoFix31 K ctx L +
        round33Coef K cg n *
          (piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card) +
        views33Det K.T cg ctx j +
        (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates31 ctx L j := by
        unfold roundDet33 round33Det; ring
    _ ≤ _ := by unfold detRoundNat33; gcongr

public theorem sum_roundDet33_le_nat (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then roundDet33 K cg ctx L j else 0) ≤
      ctx.activeRounds * detRoundNat33 K cg ctx L +
        (cg * (lg31 n + 1) + round33Coef K cg n) * (n * L.bd.card) := by
  set m := cg * (lg31 n + 1) + round33Coef K cg n
  calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        detRoundNat33 K cg ctx L + m * bdUpdates31 ctx L j else 0) :=
        sum_le_sum fun j _ ↦ by
          split_ifs
          · exact roundDet33_le K cg ctx L j
          · exact le_rfl
    _ = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then detRoundNat33 K cg ctx L
          else 0) + m * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            bdUpdates31 ctx L j else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ ≤ _ := Nat.add_le_add (as31_sum_ite_const_le _ _ _)
        (Nat.mul_le_mul_left _ (as31_sum_bdUpdates_le ctx L))

@[expose] public noncomputable def roundDetBound33 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) : ℝ :=
  (cg : ℝ) * ((lg31 n : ℝ) + 1) *
      (((ctx.σ : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) / (ctx.Δ : ℝ) ^ 2 + 1) +
        (n : ℝ) / (ctx.Δ : ℝ) ^ 2 * ((piece33CallCount ctx.σ : ℝ) * ((n : ℝ) + 1))) +
    (ctx.σ : ℝ) * ((25 * (K.Qg : ℝ) + 7000 + K.cU) * n + n * K.Kg +
      (n : ℝ) / (ctx.Δ : ℝ) ^ 2 * K.c5) +
    (round33Coef K cg n : ℝ) * ((piece33CallCount ctx.σ : ℝ) * ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2)) +
    ((3 * (ctx.σ : ℝ) + 1) * ((ctx.Δ : ℝ) ^ 2 * (2 * (K.T n : ℝ) + 671 * ((n : ℝ) + 1) + 48) +
        90 * ((n : ℝ) + 1) + cg) +
      (viewsUnit31 K.T cg n : ℝ) * (3 * (ctx.σ : ℝ) + 2) + (cg : ℝ) * ((n : ℝ) + 1) +
      (cg : ℝ) * ((ctx.σ : ℝ) + 1))

public theorem ordCost33_eq (T : ℕ → ℕ) (K : ℕ) :
    ordCost33 T n K = K * (2 * T n + 671 * (n + 1) + 48) + 90 * (n + 1) := by
  unfold ordCost33 ordBodyCost33 symCost33 rowSteps
  ring

public theorem detRoundNat33_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hΔ : 0 < ctx.Δ) :
    (detRoundNat33 K cg ctx L : ℝ) ≤ roundDetBound33 K cg ctx := by
  have hΔ2 : (0 : ℝ) < (ctx.Δ : ℝ) ^ 2 := by positivity
  have hL : ((largePieces74 ctx L).card : ℝ) ≤ (n : ℝ) / (ctx.Δ : ℝ) ^ 2 := by
    rw [le_div_iff₀ hΔ2]; exact_mod_cast largePieces74_card_mul_le ctx L
  have hS : ∑ P ∈ largePieces74 ctx L, ((pieceGround74 ctx L P).card : ℝ) ≤
      (n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2 := by
    rw [le_div_iff₀ hΔ2, sq (n : ℝ)]
    have := sum_pieceGround74_mul_le ctx L
    rw [← Nat.cast_sum]
    exact_mod_cast this
  unfold detRoundNat33 roundDetBound33
  rw [ordCost33_eq]
  push_cast
  gcongr

@[expose] public noncomputable def ledgerBound33 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℝ) : ℝ :=
  5 * (ctx.Δ : ℝ) * (roundDetBound33 K cg ctx + roundTabBound33 K cg ctx.σ n r) +
    ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
    5 * (round33Coef K cg n : ℝ) * runsBound33 ctx.σ n ctx.Δ

public theorem ld33_ledger_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) {r : ℕ} (rpos : 0 < r) (le : r ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round33Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (ledgerBound33 K cg ctx L r) := by
  refine (ld33_expected_loop_le K cg ctx L hn hΔ rpos le).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hD : ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      roundDet33 K cg ctx L j else 0) : ℕ) : ℝ) ≤
      (ctx.activeRounds : ℝ) * (detRoundNat33 K cg ctx L : ℝ) +
        ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    have := sum_roundDet33_le_nat K cg ctx L
    exact_mod_cast this
  have hc := detRoundNat33_le K cg ctx L (by omega)
  have hc0 : (0 : ℝ) ≤ (detRoundNat33 K cg ctx L : ℝ) := Nat.cast_nonneg _
  have ht0 := roundTabBound33_nonneg K cg ctx.σ hn (r := (r : ℝ)) (by exact_mod_cast rpos)
  have h1 : (ctx.activeRounds : ℝ) * (detRoundNat33 K cg ctx L : ℝ) ≤
      5 * ctx.Δ * roundDetBound33 K cg ctx := mul_le_mul hA hc hc0 (by positivity)
  have h2 : (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r ≤
      5 * ctx.Δ * roundTabBound33 K cg ctx.σ n r := mul_le_mul_of_nonneg_right hA ht0
  unfold ledgerBound33
  linarith

public theorem ld33_ledger_le_rho (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) (hρ : ctx.Δ ^ 2 ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
        (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round33Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (ledgerBound33 K cg ctx L ((ctx.Δ : ℝ) ^ 2)) := by
  rw [show ((ctx.Δ : ℝ) ^ 2) = ((ctx.Δ ^ 2 : ℕ) : ℝ) by push_cast; ring]
  exact ld33_ledger_le K cg ctx L hn hΔ (r := ctx.Δ ^ 2) (by positivity) hρ

end Explicit

end BeyondImp033Ledger

#print axioms BeyondImp033Ledger.callFamSum33_map
#print axioms BeyondImp033Ledger.callFamSum33_sum
#print axioms BeyondImp033Ledger.piece33Calls_fam
#print axioms BeyondImp033Ledger.callFamSum33_le
#print axioms BeyondImp033Ledger.callFamSum33_const
#print axioms BeyondImp033Ledger.piece33Calls_le_of_sub
#print axioms BeyondImp033Ledger.views33Charge_eq
#print axioms BeyondImp033Ledger.sum_calls_q_le
#print axioms BeyondImp033Ledger.sum_calls_exc_le
#print axioms BeyondImp033Ledger.round33Charge_le_split
#print axioms BeyondImp033Ledger.tableExp_add'
#print axioms BeyondImp033Ledger.tableExp_const_mul
#print axioms BeyondImp033Ledger.tableExp_callFamSum33
#print axioms BeyondImp033Ledger.callFamSum33_cast
#print axioms BeyondImp033Ledger.natCast_mul_ofReal
#print axioms BeyondImp033Ledger.tableExp_excFam33_le
#print axioms BeyondImp033Ledger.roundTabBound33_nonneg
#print axioms BeyondImp033Ledger.tableExp_roundTab33_le
#print axioms BeyondImp033Ledger.runsBound33_nonneg
#print axioms BeyondImp033Ledger.uavg_activeRuns33_le
#print axioms BeyondImp033Ledger.ld33_expected_loop_le
#print axioms BeyondImp033Ledger.roundDet33_le
#print axioms BeyondImp033Ledger.sum_roundDet33_le_nat
#print axioms BeyondImp033Ledger.ordCost33_eq
#print axioms BeyondImp033Ledger.detRoundNat33_le
#print axioms BeyondImp033Ledger.ld33_ledger_le
#print axioms BeyondImp033Ledger.ld33_ledger_le_rho
