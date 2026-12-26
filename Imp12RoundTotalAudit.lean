module

public import Imp12RoundBudgetAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section PiAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

public theorem uavg_pi_single (s : ι) (h : A s → ℝ) :
    uavg (fun x : (i : ι) → A i => h (x s)) = uavg h := by
  have e := uavg_equiv (Equiv.piSplitAt s A) (fun p => h p.1)
  rw [show (fun x : (i : ι) → A i => h (x s)) =
      fun x => (fun p : A s × ((j : {j // j ≠ s}) → A j) => h p.1) (Equiv.piSplitAt s A x) from
      rfl, e, uavg_prod]
  simp only [uavg_const]

public theorem uavg_pi_pair {s t : ι} (hst : s ≠ t) (g : A s → A t → ℝ) :
    uavg (fun x : (i : ι) → A i => g (x s) (x t)) =
      uavg (fun p : A s × A t => g p.1 p.2) := by
  have e := uavg_equiv (Equiv.piSplitAt s A)
    (fun p => g p.1 (p.2 ⟨t, hst.symm⟩))
  rw [show (fun x : (i : ι) → A i => g (x s) (x t)) =
      fun x => (fun p : A s × ((j : {j // j ≠ s}) → A j) => g p.1 (p.2 ⟨t, hst.symm⟩))
        (Equiv.piSplitAt s A x) from rfl, e, uavg_prod, uavg_prod]
  congr 1
  funext a
  exact uavg_pi_single (A := fun j : {j // j ≠ s} => A j) ⟨t, hst.symm⟩ (g a)

end PiAverage

public inductive RoundOrder (σ : ℕ) where
  | prev
  | search (t : Fin σ)
  | aux (t : Fin σ)
  deriving DecidableEq, Fintype

public inductive RoundLeg (σ : ℕ) where
  | step3 (t : Fin σ)
  | step9 (t : Fin σ)
  | step10 (t : Fin σ)
  | step13
  deriving DecidableEq, Fintype

namespace RoundLeg

variable {σ : ℕ}

@[expose] public def equivSum : RoundLeg σ ≃ Fin σ ⊕ Fin σ ⊕ Fin σ ⊕ Unit where
  toFun
    | step3 t => .inl t
    | step9 t => .inr (.inl t)
    | step10 t => .inr (.inr (.inl t))
    | step13 => .inr (.inr (.inr ()))
  invFun
    | .inl t => step3 t
    | .inr (.inl t) => step9 t
    | .inr (.inr (.inl t)) => step10 t
    | .inr (.inr (.inr _)) => step13
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with t | t | t | _ <;> rfl

public theorem card_eq (σ : ℕ) : Fintype.card (RoundLeg σ) = 3 * σ + 1 := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

@[expose] public def family : RoundLeg σ → RoundRowFamily
  | step3 _ => .previousFull
  | step9 t => .cumulative t.val
  | step10 t => .typed (t.val + 1)
  | step13 => .previousFull

@[expose] public def baseline : RoundLeg σ → RoundConversion
  | step3 t => .oldToSearch (t.val + 1)
  | step9 t => .previousToAuxiliary (t.val + 1)
  | step10 t => .typedToAuxiliary (t.val + 1)
  | step13 => .oldToBoundary σ

public theorem family_mem_baseline (leg : RoundLeg σ) :
    leg.family ∈ leg.baseline.views.1.families ∧ leg.family ∈ leg.baseline.views.2.families := by
  cases leg <;> simp [family, baseline, RoundConversion.views, RoundPathView.families]

end RoundLeg

namespace RoundOrder

variable {σ : ℕ}

@[expose] public def view (j : ℕ) : RoundOrder σ → RoundPathView
  | prev => if j = 0 then .previousFull else .auxiliary σ
  | search t => .search (t.val + 1)
  | aux t => .auxiliary (t.val + 1)

@[expose] public def radius {n : ℕ} (ctx : Section74Context n) (j : ℕ) : RoundOrder ctx.σ → ℤ
  | prev => ctx.radius (j - 1)
  | search _ => ctx.radius j
  | aux _ => ctx.radius j

@[expose] public def round {rounds : ℕ} (j : Fin rounds) : RoundOrder σ → Fin rounds
  | prev => ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  | search _ => j
  | aux _ => j

public theorem viewRows_pos {n : ℕ} (hn : 1 ≤ n) (hσ : 0 < σ) (j : ℕ) (o : RoundOrder σ) :
    0 < (viewRows (roundTag σ n) (o.view j)).card := by
  suffices h : ∃ f ∈ (o.view j).families, f = .previousFull ∨
      ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (f = .typed t ∨ f = .cumulative t) by
    obtain ⟨f, hf, hs⟩ := h
    obtain ⟨i, hi, -⟩ := exists_roundRow σ n f hs ⟨0, hn⟩
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact hf⟩⟩
  cases o with
  | prev =>
    by_cases h0 : j = 0
    · exact ⟨.previousFull, by simp [view, h0, RoundPathView.families], Or.inl rfl⟩
    · exact ⟨.typed σ, by simp [view, h0, RoundPathView.families],
        Or.inr ⟨σ, hσ, le_rfl, Or.inl rfl⟩⟩
  | search t => exact ⟨.previousFull, by simp [view, RoundPathView.families], Or.inl rfl⟩
  | aux t =>
    exact ⟨.typed (t.val + 1), by simp [view, RoundPathView.families],
      Or.inr ⟨t.val + 1, by omega, t.isLt, Or.inl rfl⟩⟩

end RoundOrder

section LedgerDefs

variable {n : ℕ}

public abbrev OrderTape (σ n j : ℕ) (S D : RoundOrder σ → ℕ) (o : RoundOrder σ) : Type :=
  Fin (D o) → Fin (S o) → Fin (viewRows (roundTag σ n) (o.view j)).card

public abbrev OrderSeed (σ n j : ℕ) (S : RoundOrder σ → ℕ) (o : RoundOrder σ) : Type :=
  Fin (S o) → Fin (viewRows (roundTag σ n) (o.view j)).card

public abbrev RoundTape (σ n j : ℕ) (S D : RoundOrder σ → ℕ) : Type :=
  (o : RoundOrder σ) → OrderTape σ n j S D o

@[expose] public def lastType (ctx : Section74Context n) : Fin ctx.σ :=
  ⟨ctx.σ - 1, Nat.sub_lt ctx.sigmaPos one_pos⟩

@[expose] public noncomputable def ledgerOrder (ctx : Section74Context n) (ch : OrderChoices (Fin n))
    {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (o : RoundOrder ctx.σ)
    (tp : OrderTape ctx.σ n j S D o) : List (Fin n) :=
  viewOrder ctx.point ctx.kind (o.radius ctx j) ctx.σ (o.view j) ch (z o) (o.round j) b tp

@[expose] public def pieceRowsAll (ctx : Section74Context n) (L : StaticData74 n)
    (f : RoundRowFamily) (P : Fin L.count) : Finset (Fin ((2 * ctx.σ + 1) * n)) :=
  (famRows ctx.σ n f).filter (fun i => L.pieceOf (roundCenter ctx.σ n i) = P)

@[expose] public def pieceRowsInterior (ctx : Section74Context n) (L : StaticData74 n)
    (f : RoundRowFamily) (P : Fin L.count) : Finset (Fin ((2 * ctx.σ + 1) * n)) :=
  (famRows ctx.σ n f).filter
    (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∉ L.bd)

@[expose] public def pieceRowsBoundary (ctx : Section74Context n) (L : StaticData74 n)
    (f : RoundRowFamily) (P : Fin L.count) : Finset (Fin ((2 * ctx.σ + 1) * n)) :=
  (famRows ctx.σ n f).filter
    (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∈ L.bd)

namespace RoundLeg

@[expose] public def source (ctx : Section74Context n) : RoundLeg ctx.σ → Option (RoundOrder ctx.σ)
  | step3 _ => some .prev
  | step9 t => if t.val = 0 then none
      else some (.aux ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩)
  | step10 t => some (.search t)
  | step13 => some (.search (lastType ctx))

@[expose] public def target (ctx : Section74Context n) : RoundLeg ctx.σ → RoundOrder ctx.σ
  | step3 t => .search t
  | step9 t => .aux t
  | step10 t => .aux t
  | step13 => .aux (lastType ctx)

@[expose] public def rows (ctx : Section74Context n) (L : StaticData74 n) (leg : RoundLeg ctx.σ) :
    Fin L.count → Finset (Fin ((2 * ctx.σ + 1) * n)) :=
  match leg with
  | step3 _ => pieceRowsAll ctx L leg.family
  | step9 _ => pieceRowsInterior ctx L leg.family
  | step10 _ => pieceRowsInterior ctx L leg.family
  | step13 => pieceRowsBoundary ctx L leg.family

end RoundLeg

@[expose] public noncomputable def convCost (ctx : Section74Context n) (L : StaticData74 n)
    (ch : OrderChoices (Fin n)) {rounds : ℕ} (jr : Fin rounds) (r : ℤ) (f : RoundRowFamily)
    (rowsOf : Fin L.count → Finset (Fin ((2 * ctx.σ + 1) * n)))
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (πs πt : List (Fin n)) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, legPieceCost (pieceGround74 ctx L P) (rowsOf P)
    (unitRow ctx.point ctx.kind r ctx.σ)
    (univ.image (roundRep ctx.point ctx.kind r ctx.σ f ch jr b)).card πs πt
    (pieceExc (rowsOf P) (unitRow ctx.point ctx.kind r ctx.σ)
      (roundRep ctx.point ctx.kind r ctx.σ f ch jr b) (pieceGround74 ctx L P))

@[expose] public noncomputable def insertWork (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, ∑ i ∈ pieceRowsBoundary ctx L .previousFull P,
    ((boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ).filter
      (fun x => x ∈ pieceGround74 ctx L P)).card

namespace RoundLeg

@[expose] public noncomputable def sourceList (ctx : Section74Context n) (ch : OrderChoices (Fin n))
    {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (leg : RoundLeg ctx.σ) : List (Fin n) :=
  match leg.source ctx with
  | none => []
  | some o => ledgerOrder ctx ch j S D z b o (x o)

@[expose] public noncomputable def targetList (ctx : Section74Context n) (ch : OrderChoices (Fin n))
    {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (leg : RoundLeg ctx.σ) : List (Fin n) :=
  ledgerOrder ctx ch j S D z b (leg.target ctx) (x (leg.target ctx))

@[expose] public noncomputable def cost (ctx : Section74Context n) (L : StaticData74 n)
    (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (leg : RoundLeg ctx.σ) : ℕ :=
  convCost ctx L ch j (ctx.radius j) leg.family (leg.rows ctx L) b
      (leg.sourceList ctx ch j S D z b x) (leg.targetList ctx ch j S D z b x) +
    if leg = step13 then insertWork ctx L j else 0

end RoundLeg

@[expose] public noncomputable def legBase (ctx : Section74Context n) (L : StaticData74 n)
    (ρ : ℝ) : ℝ :=
  ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) : ℝ) + repBudget n ρ +
    2 * runBudget n ρ + excBudget n ρ

end LedgerDefs

section LegProofs

variable {n : ℕ}

private theorem measurable_bits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {raw : Fin N → Ω → Bool} (meas : ∀ k, Measurable (raw k)) (F : (Fin N → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (fun k ↦ raw k ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

public theorem uavg_natCast_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) :
    0 ≤ uavg (fun ω => (f ω : ℝ)) := by
  unfold uavg
  positivity

public theorem legBase_nonneg (ctx : Section74Context n) (L : StaticData74 n) (hn : 1 ≤ n)
    {ρ : ℝ} (ρPos : 0 < ρ) : 0 ≤ legBase ctx L ρ := by
  have := repBudget_nonneg n ρPos
  have := runBudget_nonneg hn ρPos
  have := excBudget_nonneg hn ρPos
  unfold legBase
  positivity

public theorem interiorPieceRows_disjoint {m : ℕ} (L : StaticData74 n) (center : Fin m → Fin n)
    (rows : Finset (Fin m)) (pieces : Finset (Fin L.count)) :
    (pieces : Set (Fin L.count)).PairwiseDisjoint
      (fun p => rows.filter (fun i => L.pieceOf (center i) = p ∧ center i ∉ L.bd)) := by
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hab ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)

@[expose] public def prevMap (ctx : Section74Context n) (j : ℕ) :
    Fin ((2 * ctx.σ + 1) * n) → Fin ((2 * ctx.σ + 1) * n) :=
  if j = 0 then id else handoffRow ctx.σ n

public theorem prev_transport (ctx : Section74Context n) (j : ℕ) :
    Set.InjOn (prevMap ctx j) (famRows ctx.σ n .previousFull) ∧
      (∀ i ∈ famRows ctx.σ n .previousFull, prevMap ctx j i ∈
        viewRows (roundTag ctx.σ n) ((RoundOrder.prev : RoundOrder ctx.σ).view j)) ∧
      ∀ i ∈ famRows ctx.σ n .previousFull, ∀ x,
        unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x =
          unitRow ctx.point ctx.kind ((RoundOrder.prev : RoundOrder ctx.σ).radius ctx j) ctx.σ
            (prevMap ctx j i) x := by
  cases j with
  | zero =>
    simp only [prevMap, RoundOrder.view, RoundOrder.radius, ↓reduceIte, Nat.zero_sub]
    exact ⟨Set.injOn_id _, fun i hi => famRows_subset_viewRows ctx.σ
      (by simp [RoundPathView.families]) hi, fun _ _ _ => rfl⟩
  | succ k =>
    obtain ⟨h1, h2, h3⟩ := step3_source_transport ctx k
    simp only [prevMap, RoundOrder.view, RoundOrder.radius, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    exact ⟨h1, h2, h3⟩

public theorem leg_uavg_pair (ctx : Section74Context n) (L : StaticData74 n)
    (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    [∀ o, Nonempty (OrderTape ctx.σ n j S D o)]
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (leg : RoundLeg ctx.σ)
    {s : RoundOrder ctx.σ} (hs : leg.source ctx = some s) (hst : s ≠ leg.target ctx) :
    uavg (fun x : RoundTape ctx.σ n j S D => ((leg.cost ctx L ch j S D z b x : ℕ) : ℝ)) =
      uavg (fun p : OrderTape ctx.σ n j S D s × OrderTape ctx.σ n j S D (leg.target ctx) =>
        ((convCost ctx L ch j (ctx.radius j) leg.family (leg.rows ctx L) b
            (ledgerOrder ctx ch j S D z b s p.1)
            (ledgerOrder ctx ch j S D z b (leg.target ctx) p.2) +
          if leg = .step13 then insertWork ctx L j else 0 : ℕ) : ℝ)) := by
  rw [← uavg_pi_pair (A := OrderTape ctx.σ n j S D) hst (fun a c =>
    ((convCost ctx L ch j (ctx.radius j) leg.family (leg.rows ctx L) b
        (ledgerOrder ctx ch j S D z b s a)
        (ledgerOrder ctx ch j S D z b (leg.target ctx) c) +
      if leg = .step13 then insertWork ctx L j else 0 : ℕ) : ℝ))]
  congr 1
  funext x
  simp only [RoundLeg.cost, RoundLeg.sourceList, RoundLeg.targetList, hs]

public theorem ordinaryLeg_expected_le (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o)
    (leg : RoundLeg ctx.σ) (h13 : leg ≠ .step13) {s : RoundOrder ctx.σ}
    (hs : leg.source ctx = some s) (hst : s ≠ leg.target ctx)
    (hsub : ∀ P ∈ largePieces74 ctx L, leg.rows ctx L P ⊆ famRows ctx.σ n leg.family)
    (hdisj : ((largePieces74 ctx L : Finset (Fin L.count)) : Set (Fin L.count)).PairwiseDisjoint
      (leg.rows ctx L))
    (es : Fin ((2 * ctx.σ + 1) * n) → Fin ((2 * ctx.σ + 1) * n))
    (hes : Set.InjOn es (famRows ctx.σ n leg.family))
    (hesv : ∀ i ∈ famRows ctx.σ n leg.family, es i ∈ viewRows (roundTag ctx.σ n) (s.view j))
    (hesr : ∀ i ∈ famRows ctx.σ n leg.family, ∀ x,
      unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x =
        unitRow ctx.point ctx.kind (s.radius ctx j) ctx.σ (es i) x)
    (hft : leg.family ∈ ((leg.target ctx).view j).families)
    (hrt : (leg.target ctx).radius ctx j = ctx.radius j) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (legBase ctx L ρ) := by
  have : ∀ o, Nonempty (OrderTape ctx.σ n j S D o) := fun o => ⟨fun _ => z o⟩
  calc _ = ∫⁻ ω, ENNReal.ofReal (uavg (fun p :
          OrderTape ctx.σ n j S D s × OrderTape ctx.σ n j S D (leg.target ctx) =>
        ((convCost ctx L ch j (ctx.radius j) leg.family (leg.rows ctx L) (fun k ↦ raw k ω)
            (ledgerOrder ctx ch j S D z (fun k ↦ raw k ω) s p.1)
            (ledgerOrder ctx ch j S D z (fun k ↦ raw k ω) (leg.target ctx) p.2) : ℕ) : ℝ))) ∂μ :=
        lintegral_congr fun ω => by
          rw [leg_uavg_pair ctx L ch j S D z _ leg hs hst]
          simp only [h13, ↓reduceIte, add_zero]
    _ ≤ _ := conversionLeg_expected_le independent meas ρ ρPos ρLe miss hn ctx.point ctx.kind ch
          leg.family (ctx.radius j) j (largePieces74 ctx L) (pieceGround74 ctx L) (leg.rows ctx L)
          hsub hdisj (s.view j) (s.radius ctx j) (s.round j) es hes hesv hesr
          (RoundOrder.viewRows_pos hn ctx.sigmaPos j s) (z s) (D s) (hS s) (hD s)
          ((leg.target ctx).view j) ((leg.target ctx).radius ctx j) ((leg.target ctx).round j) id
          (Set.injOn_id _) (fun i hi => famRows_subset_viewRows ctx.σ hft hi)
          (fun _ _ _ => by rw [hrt]; rfl)
          (RoundOrder.viewRows_pos hn ctx.sigmaPos j _) (z _) (D _) (hS _) (hD _)

public theorem step9_first_cost (ctx : Section74Context n) (L : StaticData74 n)
    (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (t : Fin ctx.σ) (ht : t.val = 0) :
    (RoundLeg.step9 t).cost ctx L ch j S D z b x =
      ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card := by
  have hrows : ∀ P, (RoundLeg.step9 t).rows ctx L P = ∅ := by
    intro P
    simp [RoundLeg.rows, pieceRowsInterior, RoundLeg.family, ht, famRows_cumulative_zero]
  simp only [RoundLeg.cost, convCost, hrows]
  simp [legPieceCost, pieceExc]

public theorem leg_expected_le (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o)
    (leg : RoundLeg ctx.σ) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (legBase ctx L ρ +
        if leg = .step13 then 2 * (layerCountUniv ctx L j : ℝ) else 0) := by
  have : ∀ o, Nonempty (OrderTape ctx.σ n j S D o) := fun o => ⟨fun _ => z o⟩
  cases leg with
  | step3 t =>
    obtain ⟨h1, h2, h3⟩ := prev_transport ctx j
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    exact ordinaryLeg_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j S D z hS hD
      (.step3 t) (by simp) (s := .prev) rfl (by simp [RoundLeg.target])
      (fun _ _ => filter_subset _ _) (staticPieceRows_disjoint_on L _ _ _) (prevMap ctx j) h1 h2 h3
      (by simp [RoundLeg.target, RoundLeg.family, RoundOrder.view, RoundPathView.families]) rfl
  | step9 t =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    by_cases ht : t.val = 0
    · calc _ = ∫⁻ _ω, ENNReal.ofReal
            ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) : ℝ) ∂μ :=
            lintegral_congr fun ω => by
              simp only [step9_first_cost ctx L ch j S D z _ _ t ht, uavg_const]
        _ = ENNReal.ofReal
            ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) : ℝ) := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have := repBudget_nonneg n ρPos
            have := runBudget_nonneg hn ρPos
            have := excBudget_nonneg hn ρPos
            unfold legBase
            linarith
    · have ht1 : (t : ℕ) - 1 + 1 = t := by omega
      exact ordinaryLeg_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j S D z hS hD
        (.step9 t) (by simp) (s := .aux ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩)
        (by simp [RoundLeg.source, ht])
        (by simp [RoundLeg.target, Fin.ext_iff]; omega)
        (fun _ _ => filter_subset _ _) (interiorPieceRows_disjoint L _ _ _) id (Set.injOn_id _)
        (fun i hi => famRows_subset_viewRows ctx.σ
          (by simp [RoundLeg.family, RoundOrder.view, RoundPathView.families, ht1]) hi)
        (fun _ _ _ => rfl)
        (by simp [RoundLeg.target, RoundLeg.family, RoundOrder.view, RoundPathView.families]) rfl
  | step10 t =>
    simp only [reduceCtorEq, ↓reduceIte, add_zero]
    exact ordinaryLeg_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j S D z hS hD
      (.step10 t) (by simp) (s := .search t) rfl (by simp [RoundLeg.target])
      (fun _ _ => filter_subset _ _) (interiorPieceRows_disjoint L _ _ _) id (Set.injOn_id _)
      (fun i hi => famRows_subset_viewRows ctx.σ
        (by simp [RoundLeg.family, RoundOrder.view, RoundPathView.families]) hi)
      (fun _ _ _ => rfl)
      (by simp [RoundLeg.target, RoundLeg.family, RoundOrder.view, RoundPathView.families]) rfl
  | step13 =>
    simp only [↓reduceIte]
    have hvt : RoundRowFamily.cumulative ctx.σ ∈
        ((RoundOrder.aux (lastType ctx) : RoundOrder ctx.σ).view j).families := by
      simp [RoundOrder.view, lastType, RoundPathView.families]
      omega
    refine (le_of_eq ?_).trans ((step13Leg_expected_le_ctx ctx L j independent meas ρ ρPos ρLe miss
      hn ch j ((RoundOrder.search (lastType ctx) : RoundOrder ctx.σ).view j) (ctx.radius j) j id
      (Set.injOn_id _)
      (fun i hi => famRows_subset_viewRows ctx.σ
        (by simp [RoundOrder.view, RoundPathView.families]) hi)
      (fun _ _ _ => rfl) (RoundOrder.viewRows_pos hn ctx.sigmaPos j _) (z _)
      (D (.search (lastType ctx))) (hS _) (hD _)
      ((RoundOrder.aux (lastType ctx) : RoundOrder ctx.σ).view j) hvt j
      (RoundOrder.viewRows_pos hn ctx.sigmaPos j _) (z _) (D (.aux (lastType ctx))) (hS _) (hD _)).trans
      (le_of_eq ?_))
    swap
    · rfl
    refine lintegral_congr fun ω => ?_
    rw [leg_uavg_pair ctx L ch j S D z _ .step13 (s := .search (lastType ctx)) rfl
      (by simp [RoundLeg.target])]
    congr 2
    funext p
    congr 1
    simp only [↓reduceIte, convCost, insertWork, step13PieceCost, RoundLeg.rows, RoundLeg.family,
      pieceRowsBoundary, RoundLeg.target, sum_add_distrib]
    rfl

end LegProofs

section RoundTotal

variable {n : ℕ}

public theorem roundLedger_expected_le (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ leg : RoundLeg ctx.σ, leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((3 * ctx.σ + 1) * legBase ctx L ρ + 2 * (layerCountUniv ctx L j : ℝ)) := by
  have hsplit : ∀ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ leg : RoundLeg ctx.σ, leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) =
      ∑ leg : RoundLeg ctx.σ, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) := by
    intro ω
    simp only [Nat.cast_sum]
    rw [uavg_sum, ENNReal.ofReal_sum_of_nonneg (fun leg _ => uavg_natCast_nonneg _)]
  have hb := legBase_nonneg ctx L hn ρPos
  calc _ = ∫⁻ ω, ∑ leg : RoundLeg ctx.σ, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ := lintegral_congr hsplit
    _ = ∑ leg : RoundLeg ctx.σ, ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((leg.cost ctx L ch j S D z (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ :=
        lintegral_finsetSum _ fun leg _ => measurable_bits meas (fun b => ENNReal.ofReal
          (uavg (fun x : RoundTape ctx.σ n j S D => ((leg.cost ctx L ch j S D z b x : ℕ) : ℝ))))
    _ ≤ ∑ leg : RoundLeg ctx.σ, ENNReal.ofReal (legBase ctx L ρ +
          if leg = .step13 then 2 * (layerCountUniv ctx L j : ℝ) else 0) :=
        sum_le_sum fun leg _ =>
          leg_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j S D z hS hD leg
    _ = ENNReal.ofReal (∑ leg : RoundLeg ctx.σ, (legBase ctx L ρ +
          if leg = .step13 then 2 * (layerCountUniv ctx L j : ℝ) else 0)) :=
        (ENNReal.ofReal_sum_of_nonneg fun leg _ =>
          add_nonneg hb (by split_ifs <;> positivity)).symm
    _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, RoundLeg.card_eq, sum_ite_eq']
        simp only [mem_univ, ↓reduceIte, nsmul_eq_mul]
        push_cast
        ring

end RoundTotal

section Numeric

public theorem one_le_logFactor {c d n : ℕ} (hc : 1 ≤ c) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    1 ≤ logFactor c d n := by
  unfold logFactor
  have hθ : 0 < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hq : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h2 : 0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) := by
    apply div_nonneg (by positivity); linarith
  have hB : (1 : ℝ) ≤ (shrinkB c d : ℝ) := by
    have : 1 ≤ shrinkB c d := by
      unfold shrinkB
      exact Nat.mul_pos (Nat.mul_pos two_pos hc) (by positivity)
    exact_mod_cast this
  have h1 : (1 : ℝ) ≤ (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow hB (by positivity)
  have h3 : 0 ≤ 2 * Real.log n + 1 := by linarith
  nlinarith [mul_nonneg h2 h3]

public theorem legBudget_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) (s : ℝ) (hs : 0 ≤ s) :
    s + repBudget n ρ + 2 * runBudget n ρ + excBudget n ρ ≤
      10 ^ 9 * (s + (n : ℝ) ^ 2 / ρ * (Real.log n + 1) + n * ρ ^ 7 * logFactor 25 8 n) := by
  have hH : 1 ≤ logFactor 25 8 n := one_le_logFactor (by norm_num) (by norm_num) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg hnR
  have ρPos : 0 < ρ := by linarith
  set H := logFactor 25 8 n with hHdef
  have hc : (25 : ℝ) ^ ((7 : ℝ) / 8) ≤ 25 := by
    calc (25 : ℝ) ^ ((7 : ℝ) / 8) ≤ (25 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 25 := Real.rpow_one _
  have hc0 : 0 ≤ (25 : ℝ) ^ ((7 : ℝ) / 8) := by positivity
  have hρ7 : 1 ≤ ρ ^ 7 := one_le_pow₀ hρ
  have hρ47 : ρ ^ 4 ≤ ρ ^ 7 := pow_le_pow_right₀ hρ (by norm_num)
  have hρH : 1 ≤ ρ ^ 7 * H := one_le_mul_of_one_le_of_one_le hρ7 hH
  have hρ7H : ρ ^ 7 ≤ ρ ^ 7 * H := le_mul_of_one_le_right (by linarith) hH
  set Y := (n : ℝ) * ρ ^ 7 * H with hY
  set X := (n : ℝ) ^ 2 / ρ * (Real.log n + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have hnY : (n : ℝ) ≤ Y := by
    calc (n : ℝ) = n * 1 := (mul_one _).symm
      _ ≤ n * (ρ ^ 7 * H) := mul_le_mul_of_nonneg_left hρH (by positivity)
      _ = Y := by rw [hY]; ring
  have hA : (ρ + 4) ^ 4 ≤ 625 * ρ ^ 7 := by
    calc (ρ + 4) ^ 4 ≤ (5 * ρ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = 625 * ρ ^ 4 := by ring
      _ ≤ 625 * ρ ^ 7 := by linarith
  have hQ : repBudget n ρ ≤ 3125 * Y := by
    unfold repBudget
    calc 5 * (n : ℝ) * (ρ + 4) ^ 4 ≤ 5 * n * (625 * (ρ ^ 7 * H)) :=
          mul_le_mul_of_nonneg_left (hA.trans (by linarith)) (by positivity)
      _ = 3125 * Y := by rw [hY]; ring
  have hB7 : (3 * ρ + 7) ^ 7 ≤ 10 ^ 7 * ρ ^ 7 := by
    calc (3 * ρ + 7) ^ 7 ≤ (10 * ρ) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
      _ = 10 ^ 7 * ρ ^ 7 := by ring
  have hRt : 3 * (n : ℝ) / 2 * (25 : ℝ) ^ ((7 : ℝ) / 8) * H * (3 * ρ + 7) ^ 7 ≤ 375000000 * Y := by
    have hprod : (25 : ℝ) ^ ((7 : ℝ) / 8) * (3 * ρ + 7) ^ 7 ≤ 25 * (10 ^ 7 * ρ ^ 7) :=
      mul_le_mul hc hB7 (by positivity) (by norm_num)
    have hH0 : 0 ≤ H := by linarith
    calc 3 * (n : ℝ) / 2 * (25 : ℝ) ^ ((7 : ℝ) / 8) * H * (3 * ρ + 7) ^ 7 =
          (3 * n / 2 * H) * ((25 : ℝ) ^ ((7 : ℝ) / 8) * (3 * ρ + 7) ^ 7) := by ring
      _ ≤ (3 * n / 2 * H) * (25 * (10 ^ 7 * ρ ^ 7)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 375000000 * Y := by rw [hY]; ring
  have hJ : excBudget n ρ ≤ 2 * X + n := by
    unfold excBudget
    have h1 : (2 * Real.log n + 1) ≤ 2 * (Real.log n + 1) := by linarith
    have h2 : (n : ℝ) ^ 2 / ρ * (2 * Real.log n + 1) ≤ (n : ℝ) ^ 2 / ρ * (2 * (Real.log n + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc (n : ℝ) * ((n / ρ) * (2 * Real.log n + 1) + 1) =
          (n : ℝ) ^ 2 / ρ * (2 * Real.log n + 1) + n := by ring
      _ ≤ (n : ℝ) ^ 2 / ρ * (2 * (Real.log n + 1)) + n := by linarith
      _ = 2 * X + n := by rw [hX]; ring
  unfold runBudget
  linarith

@[expose] public noncomputable def roundConst (σ : ℕ) : ℝ := (3 * σ + 1) * 10 ^ 9

public theorem roundConst_nonneg (σ : ℕ) : 0 ≤ roundConst σ := by
  unfold roundConst
  positivity

public theorem roundBudget_le (σ : ℕ) {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 ≤ ρ) (s : ℝ)
    (hs : 0 ≤ s) :
    (3 * σ + 1) * (s + repBudget n ρ + 2 * runBudget n ρ + excBudget n ρ) ≤
      roundConst σ * (s + (n : ℝ) ^ 2 / ρ * (Real.log n + 1) + n * ρ ^ 7 * logFactor 25 8 n) := by
  unfold roundConst
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (legBudget_le hn hρ s hs) (by positivity)

end Numeric

section ActiveRounds

variable {n : ℕ}

public theorem activeRounds_ledger_le (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (hρ : 1 ≤ ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (hΔ : 0 < ctx.Δ) (ch : OrderChoices (Fin n)) (S D : Fin rounds → RoundOrder ctx.σ → ℕ)
    (z : (j : Fin rounds) → (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (S j) o)
    (hS : ∀ j o, shrinkS 25 8 n ≤ S j o) (hD : ∀ j o, n ≤ shrinkB 25 8 * 2 ^ D j o) :
    ∑ j ∈ univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds),
        ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
          ((∑ leg : RoundLeg ctx.σ,
            leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (roundConst ctx.σ * (ctx.activeRounds *
          ((n : ℝ) * (n / (ctx.Δ : ℝ) ^ 2) + (n : ℝ) ^ 2 / ρ * (Real.log n + 1) +
            n * ρ ^ 7 * logFactor 25 8 n)) +
        2 * n * L.bd.card) := by
  have ρPos : 0 < ρ := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hH := logFactor_nonneg (c := 25) (d := 8) (n := n) (by norm_num) hn
  have hC := roundConst_nonneg ctx.σ
  set F := univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds) with hF
  set A := (n : ℝ) * (n / (ctx.Δ : ℝ) ^ 2) with hA
  set T := (n : ℝ) ^ 2 / ρ * (Real.log n + 1) + n * ρ ^ 7 * logFactor 25 8 n with hT
  set sR := ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) : ℝ) with hsR
  have hA0 : 0 ≤ A := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hsR0 : 0 ≤ sR := Nat.cast_nonneg _
  have hRA : sR ≤ A := by
    have h := sum_pieceGround74_mul_le ctx L
    have h' : sR * (ctx.Δ : ℝ) ^ 2 ≤ (n : ℝ) * n := by rw [hsR]; exact_mod_cast h
    have hΔ2 : (0 : ℝ) < (ctx.Δ : ℝ) ^ 2 := by positivity
    rw [hA, ← mul_div_assoc]
    exact (le_div_iff₀ hΔ2).mpr h'
  set a := roundConst ctx.σ * (A + T) with ha
  have ha0 : 0 ≤ a := mul_nonneg hC (by linarith)
  have hround : ∀ j ∈ F, ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
          ((∑ leg : RoundLeg ctx.σ,
            leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
        ENNReal.ofReal (a + 2 * (layerCountUniv ctx L j : ℝ)) := by
    intro j _
    refine (roundLedger_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j (S j) (D j)
      (z j) (hS j) (hD j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := roundBudget_le ctx.σ hn hρ sR hsR0
    have h3 : roundConst ctx.σ * (sR + T) ≤ a :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    have h4 : (3 * (ctx.σ : ℝ) + 1) * legBase ctx L ρ ≤ roundConst ctx.σ * (sR + T) := by
      rw [hT, ← add_assoc]
      exact h2
    linarith
  have hcard : F.card ≤ ctx.activeRounds := by
    calc F.card = (F.image Fin.val).card :=
          (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (range ctx.activeRounds).card := card_le_card fun k hk => by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
          exact mem_range.mpr (mem_filter.mp hj).2
      _ = ctx.activeRounds := card_range _
  have hlayer : ∑ j ∈ F, layerCountUniv ctx L j ≤ n * L.bd.card := by
    calc ∑ j ∈ F, layerCountUniv ctx L j = ∑ k ∈ F.image Fin.val, layerCountUniv ctx L k :=
          (sum_image fun a _ b _ h => Fin.ext h).symm
      _ ≤ ∑ k ∈ range ctx.activeRounds, layerCountUniv ctx L k :=
          sum_le_sum_of_subset fun k hk => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
            exact mem_range.mpr (mem_filter.mp hj).2
      _ ≤ n * L.bd.card := (sum_layerCountUniv_le_boundary ctx L _).2
  calc _ ≤ ∑ j ∈ F, ENNReal.ofReal (a + 2 * (layerCountUniv ctx L j : ℝ)) := sum_le_sum hround
    _ = ENNReal.ofReal (∑ j ∈ F, (a + 2 * (layerCountUniv ctx L j : ℝ))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        have h1 : (F.card : ℝ) * a ≤ (ctx.activeRounds : ℝ) * a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha0
        have h2 : (∑ j ∈ F, (layerCountUniv ctx L j : ℝ)) ≤ (n : ℝ) * L.bd.card := by
          exact_mod_cast hlayer
        have h3 : (ctx.activeRounds : ℝ) * a =
            roundConst ctx.σ * (ctx.activeRounds * (A + T)) := by
          rw [ha]; ring
        rw [hT] at h3
        linarith

public theorem activeRounds_ledger_le_fiveΔ (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (hρ : 1 ≤ ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (hΔ : 0 < ctx.Δ) (ch : OrderChoices (Fin n)) (S D : Fin rounds → RoundOrder ctx.σ → ℕ)
    (z : (j : Fin rounds) → (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (S j) o)
    (hS : ∀ j o, shrinkS 25 8 n ≤ S j o) (hD : ∀ j o, n ≤ shrinkB 25 8 * 2 ^ D j o) :
    ∑ j ∈ univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds),
        ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
          ((∑ leg : RoundLeg ctx.σ,
            leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (roundConst ctx.σ * (5 * ctx.Δ *
          ((n : ℝ) * (n / (ctx.Δ : ℝ) ^ 2) + (n : ℝ) ^ 2 / ρ * (Real.log n + 1) +
            n * ρ ^ 7 * logFactor 25 8 n)) +
        2 * n * L.bd.card) := by
  refine (activeRounds_ledger_le ctx L independent meas ρ hρ ρLe miss hn hΔ ch S D z hS hD).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have ρPos : 0 < ρ := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hH := logFactor_nonneg (c := 25) (d := 8) (n := n) (by norm_num) hn
  have hC := roundConst_nonneg ctx.σ
  have hact : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hB : 0 ≤ (n : ℝ) * (n / (ctx.Δ : ℝ) ^ 2) + (n : ℝ) ^ 2 / ρ * (Real.log n + 1) +
      n * ρ ^ 7 * logFactor 25 8 n := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hact hB) hC
  linarith

end ActiveRounds

#print axioms uavg_pi_single
#print axioms uavg_pi_pair
#print axioms RoundLeg.card_eq
#print axioms RoundLeg.family_mem_baseline
#print axioms RoundOrder.viewRows_pos
#print axioms uavg_natCast_nonneg
#print axioms legBase_nonneg
#print axioms interiorPieceRows_disjoint
#print axioms prev_transport
#print axioms leg_uavg_pair
#print axioms ordinaryLeg_expected_le
#print axioms step9_first_cost
#print axioms leg_expected_le
#print axioms roundLedger_expected_le
#print axioms one_le_logFactor
#print axioms legBudget_le
#print axioms roundConst_nonneg
#print axioms roundBudget_le
#print axioms activeRounds_ledger_le
#print axioms activeRounds_ledger_le_fiveΔ

end ImproveAudit
