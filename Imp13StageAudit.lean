module

public import Top74StageAudit
public import Imp12SamplerRamAudit
public import Imp12RoundTotalAudit
public import Imp12OrderMathAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory UDG UDG.Ram UDG.Spec
open scoped ENNReal

section Reindex

public theorem stg31_uavg_comp_of_fiber {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω]
    [DecidableEq Ω'] (Φ : Ω → Ω')
    (hfib : ∀ y, ((univ.filter fun x => Φ x = y).card : ℝ) * Fintype.card Ω' = Fintype.card Ω)
    (f : Ω' → ℝ) : uavg (fun x => f (Φ x)) = uavg f := by
  have : Nonempty Ω' := ⟨Φ (Classical.arbitrary Ω)⟩
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hΩ' : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  unfold uavg
  rw [← Finset.sum_fiberwise univ Φ (fun x => f (Φ x))]
  have hy : ∀ y, ∑ x ∈ univ.filter (fun x => Φ x = y), f (Φ x) =
      ((univ.filter fun x => Φ x = y).card : ℝ) * f y := by
    intro y
    rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  simp_rw [hy]
  have hc : ∀ y, ((univ.filter fun x => Φ x = y).card : ℝ) =
      Fintype.card Ω / Fintype.card Ω' := fun y => by
    rw [eq_div_iff hΩ'.ne']; exact hfib y
  simp_rw [hc, ← Finset.mul_sum]
  field_simp

public theorem stg31_uavg_comp_injective {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype A] [Nonempty A] (e : J → I) (he : Function.Injective e)
    (f : (J → A) → ℝ) : uavg (fun u : I → A => f (u ∘ e)) = uavg f := by
  classical
  let e' : J ≃ Set.range e := Equiv.ofInjective e he
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ : I => A)
  let g : ({i // i ∈ Set.range e} → A) → ℝ := fun v => f (v ∘ e')
  have hg : ∀ u : I → A, f (u ∘ e) = (fun p => g p.1) (E u) := fun u => rfl
  simp_rw [hg]
  rw [uavg_equiv E (fun p => g p.1), uavg_prod]
  simp only [uavg_const]
  exact uavg_equiv (Equiv.arrowCongr e'.symm (Equiv.refl A)) f

public theorem stg31_uavg_pi_map {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Fintype (B i)]
    (π : ∀ i, A i → B i) (hπ : ∀ i (h : B i → ℝ), uavg (fun a => h (π i a)) = uavg h)
    (f : (∀ i, B i) → ℝ) : uavg (fun x : ∀ i, A i => f (fun i => π i (x i))) = uavg f := by
  classical
  have hB : ∀ i, Nonempty (B i) := fun i => ⟨π i (Classical.arbitrary _)⟩

  have hfib1 : ∀ i (b : B i),
      ((univ.filter fun a => π i a = b).card : ℝ) * Fintype.card (B i) = Fintype.card (A i) := by
    intro i b
    have h := hπ i (fun b' => if b' = b then (1 : ℝ) else 0)
    unfold uavg at h
    simp only [sum_boole] at h
    have hA : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
    have hBc : (0 : ℝ) < Fintype.card (B i) := by exact_mod_cast Fintype.card_pos
    have h1 : ((univ.filter fun b' : B i => b' = b).card : ℝ) = 1 := by
      rw [Finset.filter_eq' univ b]; simp
    rw [h1, div_eq_div_iff hA.ne' hBc.ne', one_mul] at h
    exact h
  refine stg31_uavg_comp_of_fiber (fun x : ∀ i, A i => fun i => π i (x i)) (fun y => ?_) f
  have hset : (univ.filter fun x : ∀ i, A i => (fun i => π i (x i)) = y) =
      Fintype.piFinset (fun i => univ.filter fun a => π i a = y i) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset, Fintype.card_piFinset, Fintype.card_pi, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hfib1 i (y i)

end Reindex

section TableProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public def stg31TableProj {R S M D : ℕ} {c : ι → ℕ} (hc : ∀ o, 0 < c o)
    (row : ι × Fin D → Fin R) (u : Fin R → Fin S → Fin M) :
    (o : ι) → Fin D → Fin S → Fin (c o) :=
  fun o i s => omModFin (hc o) (u (row (o, i)) s)

public theorem stg31_uavg_tableProj {R S M D : ℕ} {c : ι → ℕ} (hc : ∀ o, 0 < c o) (hM : 0 < M)
    (hdvd : ∀ o, c o ∣ M) (row : ι × Fin D → Fin R) (hrow : Function.Injective row)
    (f : ((o : ι) → Fin D → Fin S → Fin (c o)) → ℝ) :
    uavg (fun u : Fin R → Fin S → Fin M => f (stg31TableProj hc row u)) = uavg f := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩

  let G1 : (Fin R × Fin S → Fin M) → ℝ := fun u' =>
    f (stg31TableProj hc row (Equiv.curry (Fin R) (Fin S) (Fin M) u'))
  have s1 : uavg (fun u : Fin R → Fin S → Fin M => f (stg31TableProj hc row u)) = uavg G1 := by
    rw [← uavg_equiv (Equiv.curry (Fin R) (Fin S) (Fin M)).symm G1]
    rfl

  let e : ι × Fin D × Fin S → Fin R × Fin S := fun x => (row (x.1, x.2.1), x.2.2)
  have he : Function.Injective e := by
    rintro ⟨o, i, s⟩ ⟨o', i', s'⟩ h
    simp only [e, Prod.mk.injEq] at h
    have := hrow h.1
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2, h.2]
  let G2 : (ι × Fin D × Fin S → Fin M) → ℝ := fun v =>
    f (fun o i s => omModFin (hc o) (v (o, i, s)))
  have s2 : uavg G1 = uavg G2 := by
    rw [← stg31_uavg_comp_injective e he G2]
    rfl

  let E3 : (ι × Fin D × Fin S → Fin M) ≃ (ι → Fin D → Fin S → Fin M) :=
    { toFun := fun v o i s => v (o, i, s)
      invFun := fun w x => w x.1 x.2.1 x.2.2
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  let G3 : (ι → Fin D → Fin S → Fin M) → ℝ := fun w =>
    f (fun o i s => omModFin (hc o) (w o i s))
  have s3 : uavg G2 = uavg G3 := uavg_equiv E3 G3

  have s4 : uavg G3 = uavg f :=
    stg31_uavg_pi_map (A := fun _ : ι => Fin D → Fin S → Fin M)
      (B := fun o => Fin D → Fin S → Fin (c o))
      (fun o t i s => omModFin (hc o) (t i s))
      (fun o h => om_uavg_mod_tape (hc o) hM (hdvd o) h) f
  rw [s1, s2, s3, s4]

end TableProj

section RoundTapeProj

variable {σ n : ℕ}

@[expose] public def stg31RoundTape {R S D : ℕ} (hn : 1 ≤ n) (hσ : 0 < σ) (j : ℕ)
    (row : RoundOrder σ × Fin D → Fin R) (u : Fin R → Fin S → Fin (6 * n)) :
    RoundTape σ n j (fun _ => S) (fun _ => D) :=
  stg31TableProj (c := fun o : RoundOrder σ => (viewRows (roundTag σ n) (o.view j)).card)
    (fun o => RoundOrder.viewRows_pos hn hσ j o) row u

public theorem stg31_uavg_roundTape {R S D : ℕ} (hn : 1 ≤ n) (hσ : 0 < σ) (j : ℕ)
    (row : RoundOrder σ × Fin D → Fin R) (hrow : Function.Injective row)
    (f : RoundTape σ n j (fun _ => S) (fun _ => D) → ℝ) :
    uavg (fun u : Fin R → Fin S → Fin (6 * n) => f (stg31RoundTape hn hσ j row u)) = uavg f :=
  stg31_uavg_tableProj (c := fun o : RoundOrder σ => (viewRows (roundTag σ n) (o.view j)).card)
    (fun o => RoundOrder.viewRows_pos hn hσ j o) (by omega)
    (fun o => om_viewRows_card_dvd σ n _ (RoundOrder.viewRows_pos hn hσ j o)) row hrow f

public theorem stg31_roundLedger_expected_le_global (ctx : Section74Context n)
    (L : StaticData74 n) {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}
    (independent : ProbabilityTheory.iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (j : Fin rounds) {R S D : ℕ}
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (fun _ => S) o)
    (hS : shrinkS 25 8 n ≤ S) (hD : n ≤ shrinkB 25 8 * 2 ^ D)
    (row : RoundOrder ctx.σ × Fin D → Fin R) (hrow : Function.Injective row) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun u : Fin R → Fin S → Fin (6 * n) =>
        ((∑ leg : RoundLeg ctx.σ, leg.cost ctx L ch j (fun _ => S) (fun _ => D) z
          (fun k ↦ raw k ω) (stg31RoundTape hn ctx.sigmaPos j row u) : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((3 * ctx.σ + 1) * legBase ctx L ρ + 2 * (layerCountUniv ctx L j : ℝ)) := by
  have h := roundLedger_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j
    (fun _ => S) (fun _ => D) z (fun _ => hS) (fun _ => hD)
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
  rw [stg31_uavg_roundTape hn ctx.sigmaPos (j : ℕ) row hrow
    (fun x => ((∑ leg : RoundLeg ctx.σ, leg.cost ctx L ch j (fun _ => S) (fun _ => D) z
      (fun k ↦ raw k ω) x : ℕ) : ℝ))]

@[expose] public def stg31Row {K D : ℕ} (g : RoundOrder σ → Fin K) (x : RoundOrder σ × Fin D) :
    Fin (K * D) :=
  finProdFinEquiv (g x.1, x.2)

public theorem stg31Row_injective {K D : ℕ} {g : RoundOrder σ → Fin K}
    (hg : Function.Injective g) : Function.Injective (stg31Row (D := D) g) := by
  rintro ⟨o, i⟩ ⟨o', i'⟩ h
  have h' := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at h'
  rw [hg h'.1, h'.2]

end RoundTapeProj

section Stage

@[expose] public noncomputable def stg31DrawCost (M b N : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * (14 * (b * ((2 : ℝ≥0∞) ^ b / M))) + ((28 * N + 3 : ℕ) : ℝ≥0∞)

public theorem stg31DrawCost_lt_top {M b N : ℕ} (hM : 0 < M) : stg31DrawCost M b N < ⊤ := by
  unfold stg31DrawCost
  have h : (2 : ℝ≥0∞) ^ b / M ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by exact_mod_cast hM.ne')
  refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.natCast_lt_top _⟩
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h.lt_top))

public structure Stg31DrawReady {w : ℕ} (σ1 : Store w) (Cs M b q N : ℕ) : Prop where
  params : SmpParams σ1.memory Cs M b
  count : σ1.memory (BitVec.ofNat w (Cs + 3)) = some (.word (BitVec.ofNat w N))
  ptr : σ1.memory (BitVec.ofNat w (Cs + 4)) = some (.word (BitVec.ofNat w q))

@[expose] public def Stg31ContFree {w : ℕ} (cont : Stmt) (σ1 : Store w) (Cs q R S M : ℕ)
    (z : Fin M) (d : ℕ∞) (cost : (Fin R → Fin S → Fin M) → ℝ) : Prop :=
  ∀ (l : List (Fin M)) (out : Store w), l.length = R * S →
    SmpPreInv out.memory σ1.memory Cs q (R * S) l →
    ∃ steps : ℕ, (steps : ℝ) ≤ cost (smpReadTable out.memory q R S z) ∧
      ∀ suffix : BitTape, Exec suffix cont out 0 steps (.returned d)

@[expose] public def Stg31ComposeNext (mid : Stmt) (Cs : ℕ) (cont next : Stmt) : Prop :=
  ∀ {w : ℕ} {tape : BitTape} {c c' k1 k2 k3 : ℕ} {σ s1 out : Store w} {result : ℕ∞},
    Exec tape mid σ c k1 (.normal s1 c) →
    Exec tape (smpPreDrawProgram Cs) s1 c k2 (.normal out c') →
    Exec tape cont out c' k3 (.returned result) →
    Exec tape next σ c (k1 + k2 + k3) (.returned result)

public theorem stg31_composeNext_seq (mid : Stmt) (Cs : ℕ) (cont : Stmt) :
    Stg31ComposeNext mid Cs cont (.seq mid (.seq (smpPreDrawProgram Cs) cont)) := by
  intro w tape c c' k1 k2 k3 σ s1 out result r1 r2 r3
  rw [Nat.add_assoc]
  exact Exec.seqNormal r1 (Exec.seqNormal r2 r3)

public theorem stg31_composeNext_seq' (mid : Stmt) (Cs : ℕ) (cont : Stmt) :
    Stg31ComposeNext mid Cs cont (.seq (.seq mid (smpPreDrawProgram Cs)) cont) := by
  intro w tape c c' k1 k2 k3 σ s1 out result r1 r2 r3
  exact Exec.seqNormal (Exec.seqNormal r1 r2) r3

variable {w : ℕ}

public theorem stg31_next_returns {σ σ1 : Store w} {mid cont next : Stmt}
    {kmid Cs M b q R S : ℕ} {z : Fin M} {d : ℕ∞} {cost : (Fin R → Fin S → Fin M) → ℝ}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hq : Cs + 5 ≤ q) (hfit : q + R * S < 2 ^ w)
    (midRun : ∀ tape, Exec tape mid σ 0 kmid (.normal σ1 0))
    (ready : Stg31DrawReady σ1 Cs M b q (R * S))
    (composeNext : Stg31ComposeNext mid Cs cont next)
    (free : Stg31ContFree cont σ1 Cs q R S M z d cost)
    {tape : BitTape} {c : ℕ}
    (hd : (driver M b (fun l => decide (l.length < R * S)) (R * S) [] (shiftTape c tape)).isSome) :
    ∃ k, Exec tape next σ c k (.returned d) := by
  obtain ⟨⟨l, kd⟩, hdl⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨steps, out, run, hlen, -, inv, -⟩ :=
    smpPreDraw_exec (C := Cs) (p := q) (N := R * S) hbw hMb hq hfit ready.params ready.count
      ready.ptr hdl
  obtain ⟨s', -, every⟩ := free l out hlen inv
  have m1 : Exec tape mid σ c kmid (.normal σ1 c) := by
    simpa [Outcome.shiftCursor] using (midRun (shiftTape c tape)).shift (t := c)
  have m3 : Exec tape cont out (c + kd) s' (.returned d) := by
    simpa [Outcome.shiftCursor] using (every (shiftTape (c + kd) tape)).shift (t := c + kd)
  exact ⟨_, composeNext m1 run m3⟩

public theorem stg31_ae_allCursors {M b : ℕ} (hM : 0 < M) (hMb : M ≤ 2 ^ b) (N : ℕ) :
    ∀ᵐ tape ∂fairTape, ∀ c : ℕ,
      (driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape)).isSome := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_shiftTape c).quasiMeasurePreserving.ae
    (ae_driver_isSome (next := fun l => decide (l.length < N)) hM hMb N [])

public theorem stg31_next_lintegral_le (σ σ1 : Store w) (mid cont next : Stmt) (kmid : ℕ)
    {Cs M b q R S : ℕ} (hM : 0 < M) (hbw : b < w) (hMb : M ≤ 2 ^ b) (hq : Cs + 5 ≤ q)
    (hfit : q + R * S < 2 ^ w)
    (midRun : ∀ tape, Exec tape mid σ 0 kmid (.normal σ1 0))
    (ready : Stg31DrawReady σ1 Cs M b q (R * S))
    (composeNext : Stg31ComposeNext mid Cs cont next)
    (d : ℕ∞) (z : Fin M) (cost : (Fin R → Fin S → Fin M) → ℝ) (hcost : ∀ u, 0 ≤ cost u)
    (free : Stg31ContFree cont σ1 Cs q R S M z d cost) :
    (∀ᵐ suffix ∂fairTape, ∃ k, Exec suffix next σ 0 k (.returned d)) ∧
      ∫⁻ tape, runtime (machineStep next.toProgram) (σ.at 0) tape ∂fairTape ≤
        (kmid : ℝ≥0∞) + stg31DrawCost M b (R * S) + ENNReal.ofReal (uavg cost) := by
  have hMw : M < 2 ^ w := lt_of_le_of_lt hMb (smp_pow_lt hbw)
  obtain ⟨dcost, dmeas, dint, ddom⟩ :=
    smpPreDraw_expected_steps (σ := σ1) (C := Cs) (p := q) (N := R * S) hM hbw hMb hq hfit
      ready.params ready.count ready.ptr
  have inv1 : ∀ {tape k out c}, Exec tape (.seq mid (smpPreDrawProgram Cs)) σ 0 k (.normal out c) →
      ∃ k2, k = kmid + k2 ∧ Exec tape (smpPreDrawProgram Cs) σ1 0 k2 (.normal out c) := by
    intro tape k out c run
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨hk, ho⟩ := r1.deterministic (midRun tape)
      cases ho
      subst hk
      exact ⟨_, rfl, r2⟩
  let G : BitTape → ℝ≥0∞ := fun t =>
    (driver M b (fun l => decide (l.length < R * S)) (R * S) [] t).elim 0
      (fun p => ENNReal.ofReal (cost (decodeTape R S z p.1)))
  have key := lintegral_runtime_staged_le_ae σ next (.seq mid (smpPreDrawProgram Cs)) cont 0
    (fun rfirst rnext ↦ by
      obtain ⟨k2, rfl, r2⟩ := inv1 rfirst
      simpa only [Nat.add_zero] using composeNext (midRun _) r2 rnext)
    (by
      filter_upwards [smpPreDraw_ae_terminates (σ := σ1) (C := Cs) (p := q) (N := R * S) hM hbw
        hMb hq hfit ready.params ready.count ready.ptr] with tape h
      obtain ⟨steps, out, c', run⟩ := h
      exact ⟨kmid + steps, out, c', Exec.seqNormal (midRun tape) run⟩)
    (fun tape ↦ (kmid : ℝ≥0∞) + dcost tape) (measurable_const.add dmeas) G
    (ae_of_all _ fun tape k out c run ↦ by
      obtain ⟨k2, rfl, r2⟩ := inv1 run
      have hk : ((kmid + k2 : ℕ) : ℝ≥0∞) ≤ (kmid : ℝ≥0∞) + dcost tape := by
        push_cast
        exact add_le_add le_rfl (ddom tape k2 _ r2)
      cases hd : driver M b (fun l => decide (l.length < R * S)) (R * S) [] tape with
      | none =>
        rw [← shiftTape_zero_smp tape] at hd
        exact absurd r2 (smpPreDraw_none hbw hMb hq hfit ready.params ready.count ready.ptr hd _ _)
      | some pr =>
        obtain ⟨l, kd⟩ := pr
        have hd0 := hd
        rw [← shiftTape_zero_smp tape] at hd0
        obtain ⟨st', out', run', hlen, -, inv, -⟩ :=
          smpPreDraw_exec (C := Cs) (p := q) (N := R * S) hbw hMb hq hfit ready.params
            ready.count ready.ptr hd0
        have hout : out' = out := (Outcome.normal.inj (run'.deterministic r2).2).1
        subst hout
        obtain ⟨s', hs', every⟩ := free l out' hlen inv
        obtain ⟨returns, eq⟩ := RunsTapeFree.lintegral_runtime (next := cont) (final := out')
          ⟨d, every⟩
        refine ⟨hk, returns, ?_⟩
        rw [eq]
        have hG : G tape = ENNReal.ofReal (cost (decodeTape R S z l)) := by
          simp only [G, hd, Option.elim]
        rw [hG, ← smpReadTable_eq_decodeTape z hMw inv.arr hlen, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hs')
  have hGint : ∫⁻ t, G t ∂fairTape = ENNReal.ofReal (uavg cost) :=
    lintegral_ofReal_fullTape_eq_uavg hM hMb R S z hcost
  rw [lintegral_add_left measurable_const, lintegral_const, fairTape_univ, mul_one, hGint,
    Nat.cast_zero, zero_add] at key
  refine ⟨?_, key.trans ?_⟩
  · filter_upwards [ae_driver_isSome (next := fun l => decide (l.length < R * S)) hM hMb (R * S) []]
      with tape h
    rw [← shiftTape_zero_smp tape] at h
    exact stg31_next_returns hbw hMb hq hfit midRun ready composeNext free h
  · gcongr
    exact dint

end Stage

section MainPath

public theorem stg31_bernMass_eq_one (m r N : ℕ) :
    ∑ t : Fin N → Bool, ∏ j, bernProb m r (t j) = 1 := by
  have h := lintegral_comp_bernOutcomeVec m r N (fun _ ↦ 1)
  simp only [mul_one, lintegral_const, one_mul] at h
  rw [← h, fairTape_univ]

public theorem stg31_mainPath {K n : ℕ} {point : Input n} {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial)
    {m r work p N : ℕ} (σ0 : Store (wordWidth K n)) (pre target next mid cont : Stmt)
    (k0 overhead kmid : ℕ)
    (prefixRun : ∀ tape, Exec tape pre initial.store 0 k0 (.normal σ0 0))
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ wordWidth K n) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ wordWidth K n) (st : BernFamilyState σ0 m r work p N)
    (compose : ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial.store 0 (k0 + familySteps + overhead + nextSteps)
        (.returned result))
    {Cs M b q R S : ℕ} (hM : 0 < M) (hbw : b < wordWidth K n) (hMb : M ≤ 2 ^ b)
    (hq : Cs + 5 ≤ q) (hfit : q + R * S < 2 ^ wordWidth K n)
    (composeNext : Stg31ComposeNext mid Cs cont next)
    (d : ℕ∞) (z : Fin M) (contCost : (Fin N → Bool) → (Fin R → Fin S → Fin M) → ℝ)
    (hcost : ∀ t u, 0 ≤ contCost t u)
    (stage : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ0 0 k (.normal final cursor) → StoresTable final p t →
      ∃ σ1 : Store (wordWidth K n), (∀ tape', Exec tape' mid final 0 kmid (.normal σ1 0)) ∧
        Stg31DrawReady σ1 Cs M b q (R * S) ∧ Stg31ContFree cont σ1 Cs q R S M z d (contCost t)) :
    (∀ tape steps, observe target.toProgram K point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe target.toProgram K point tape steps =
        .returned result time → result = d) ∧
      (∀ᵐ tape ∂fairTape, Returns target.toProgram K point tape) ∧
      expectedSteps target.toProgram K n point ≤
        k0 + (33 * N + 1) + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) *
          ((kmid : ℝ≥0∞) + stg31DrawCost M b (R * S) + ENNReal.ofReal (uavg (contCost t))) ∧
      expectedSteps target.toProgram K n point ≤
        k0 + (33 * N + 1) + overhead + ((kmid : ℝ≥0∞) + stg31DrawCost M b (R * S) +
          ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * ENNReal.ofReal (uavg (contCost t))) := by
  have bound := expectedSteps_prefix_bernFamily_le init σ0 pre target next k0 overhead prefixRun
    pos le fits apart room st compose
    (fun t ↦ (kmid : ℝ≥0∞) + stg31DrawCost M b (R * S) + ENNReal.ofReal (uavg (contCost t)))
    (fun t tape k final cursor run table ↦ by
      obtain ⟨σ1, midRun, ready, free⟩ := stage t tape k final cursor run table
      obtain ⟨ae, h⟩ := stg31_next_lintegral_le final σ1 mid cont next kmid hM hbw hMb hq hfit
        midRun ready composeNext d z (contCost t) (hcost t) free
      refine ⟨?_, h⟩
      filter_upwards [ae] with s hs
      obtain ⟨k, hk⟩ := hs
      exact ⟨k, d, hk⟩)
  have almostSure : ∀ᵐ tape ∂fairTape, ∃ k, Exec tape target initial.store 0 k (.returned d) := by
    filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room st,
      bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room st,
      stg31_ae_allCursors hM hMb (R * S)] with tape h hout hall
    obtain ⟨k, final, cursor, run⟩ := h
    obtain ⟨σ1, midRun, ready, free⟩ := stage (bernOutcomeVec m r N tape) tape k final cursor run
      (fun j ↦ hout k final cursor run j j.isLt)
    obtain ⟨k', hk'⟩ := stg31_next_returns hbw hMb hq hfit midRun ready composeNext free
      (hall cursor)
    exact ⟨_, compose run hk'⟩
  obtain ⟨F1, F2, F5⟩ := lasVegasInput_of_ae_exec init d almostSure
  refine ⟨F1, F2, F5, bound, bound.trans (le_of_eq ?_)⟩
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem stg31_bound_lt_top {m r N M b R S k0 overhead kmid : ℕ} (hM : 0 < M)
    (G : (Fin N → Bool) → ℝ) :
    (k0 : ℝ≥0∞) + (33 * N + 1) + overhead + ((kmid : ℝ≥0∞) + stg31DrawCost M b (R * S) +
      ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * ENNReal.ofReal (G t)) < ⊤ := by
  have hP : ∀ t : Fin N → Bool, ∏ j, bernProb m r (t j) ≠ ⊤ := fun t ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (f := fun t : Fin N → Bool ↦ ∏ j, bernProb m r (t j))
        (fun _ _ ↦ zero_le) (mem_univ t)).trans (stg31_bernMass_eq_one m r N).le)
  have hsum : ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * ENNReal.ofReal (G t) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun t _ ↦ ENNReal.mul_lt_top (hP t).lt_top ENNReal.ofReal_lt_top
  have hD := stg31DrawCost_lt_top (b := b) (N := R * S) hM
  have h33 : (33 * (N : ℝ≥0∞) + 1) < ⊤ := by finiteness
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.natCast_lt_top _, h33⟩, ENNReal.natCast_lt_top _⟩,
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, hD⟩, hsum⟩⟩

end MainPath

#print axioms stg31_uavg_comp_of_fiber
#print axioms stg31_uavg_comp_injective
#print axioms stg31_uavg_pi_map
#print axioms stg31_uavg_tableProj
#print axioms stg31_uavg_roundTape
#print axioms stg31_roundLedger_expected_le_global
#print axioms stg31Row_injective
#print axioms stg31DrawCost_lt_top
#print axioms stg31_composeNext_seq
#print axioms stg31_composeNext_seq'
#print axioms stg31_next_returns
#print axioms stg31_ae_allCursors
#print axioms stg31_next_lintegral_le
#print axioms stg31_bernMass_eq_one
#print axioms stg31_mainPath
#print axioms stg31_bound_lt_top

end ImproveAudit
