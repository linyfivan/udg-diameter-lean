module

public import BeyondImp034PrefixAudit
public import BeyondImp033DriverAudit
public import Imp13MainAudit

namespace BeyondImp034Stage

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp034Param BeyondImp034Prefix BeyondImp033Layout BeyondImp033Spec BeyondImp033Driver
open scoped ENNReal

@[expose] public def draws34Prologue : Stmt :=
  .seq (copyWordCell dir74N 128) (.seq (copyWordCell dir31D 129)
    (.seq (copyWordCell dir74Rho 131) (copyWordCell dir31Draws 132)))

@[expose] public def cont34Rest : Stmt :=
  .seq fillPos31 (.seq rounds33 main74Ret)

@[expose] public def cont34 : Stmt :=
  .seq draws34Prologue (.seq (smpPreDrawProgram 128) cont34Rest)

@[expose] public def main34Full : Stmt := main34 cont34

section Costs
variable {n : ℕ}

@[expose] public def draws33Of {K m : ℕ} (U : Fin 1 → Fin K → Fin m) : Fin K → Fin m := U 0

public theorem uavg_draws33Of {K m : ℕ} (f : (Fin K → Fin m) → ℝ) :
    uavg (fun U : Fin 1 → Fin K → Fin m ↦ f (draws33Of U)) = uavg f :=
  uavg_equiv (Equiv.funUnique (Fin 1) (Fin K → Fin m)) f

@[expose] public noncomputable def loop33Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℕ :=
  ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round33Charge K cg ctx L t u j else 0)

@[expose] public noncomputable def cont34Cost (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℝ :=
  (loop33Charge K cg ctx L t u : ℝ) + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ)

public theorem cont34Cost_nonneg (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) : 0 ≤ cont34Cost K cg ctx L t u := by
  unfold cont34Cost; positivity

@[expose] public def draw33Nat (n K : ℕ) : ℕ := K * (28 * lay31D n + 28) + 3

end Costs

section Prologue
variable {n : ℕ}

@[expose] public def draws34Mem (K : ℕ) (m : Mem (wordWidth 96 n)) : Mem (wordWidth 96 n) :=
  cellUpdate (cellUpdate (cellUpdate (cellUpdate m 128
    (.word (BitVec.ofNat _ n))) 129 (.word (BitVec.ofNat _ (lay31D n)))) 131
    (.word (BitVec.ofNat _ K))) 132 (.word (BitVec.ofNat _ (lay31Draws n)))

public theorem draws34Prologue_spec {m : Mem (wordWidth 96 n)} {K : ℕ}
    (dn : Holds m dir74N n) (dD : Holds m dir31D (lay31D n)) (dK : Holds m dir74Rho K)
    (dq : Holds m dir31Draws (lay31Draws n)) :
    MemSpec draws34Prologue m (Writes 16 (draws34Mem K m)) := by
  have hb := word_big n
  have e0 : dir74N = 193 := rfl
  have e1 : dir31D = 216 := rfl
  have e2 : dir74Rho = 198 := rfl
  have e3 : dir31Draws = 213 := rfl
  unfold draws34Prologue
  refine MemSpec.bind (copyWordCell_spec (dst := 128) dn (by omega) (by omega)) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := dir31D) (dst := 129)
    (v := BitVec.ofNat _ (lay31D n)) ?_ (by omega) (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact dD
  rintro k2 m2 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := dir74Rho) (dst := 131)
    (v := BitVec.ofNat _ K) ?_ (by omega) (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact dK
  rintro k3 m3 ⟨rfl, rfl⟩
  refine MemSpec.mono (copyWordCell_spec (src := dir31Draws) (dst := 132)
    (v := BitVec.ofNat _ (lay31Draws n)) ?_ (by omega) (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact dq
  rintro k m' ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

public theorem draws34Mem_frame (K : ℕ) (m : Mem (wordWidth 96 n)) :
    FrameOn (mn31W n) m (draws34Mem K m) := by
  have hb := word_big n
  unfold draws34Mem
  refine FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.refl _ m)
    (by omega) ?_) (by omega) ?_) (by omega) ?_) (by omega) ?_ <;> (unfold mn31W; omega)

public theorem drawsAt34_of_smpArray (ctx : Section74Context n) {m : Mem (wordWidth 96 n)}
    {l : List (Fin n)} (hcap : lay33Draws n + ctx.Δ ^ 2 ≤ segBase n 28)
    (harr : SmpArray m (lay33Draws n) l) (hlen : l.length = 1 * ctx.Δ ^ 2) (z : Fin n) :
    DrawsAt33 ctx (draws33Of (smpReadTable m (lay33Draws n) 1 (ctx.Δ ^ 2) z)) m := by
  refine ⟨hcap, fun i ↦ ?_⟩
  have fit : n < 2 ^ wordWidth 96 n := lay31_n_lt n
  have e : ((finProdFinEquiv ((0 : Fin 1), i) : Fin (1 * ctx.Δ ^ 2)) : ℕ) = i := by
    simp [finProdFinEquiv_apply_val]
  have hq : (i : ℕ) < l.length := by rw [hlen]; have := i.isLt; omega
  have hlt : (l[(i : ℕ)] : ℕ) < 2 ^ wordWidth 96 n := lt_trans (l[(i : ℕ)]).isLt fit
  have hv : ((draws33Of (smpReadTable m (lay33Draws n) 1 (ctx.Δ ^ 2) z) i : Fin n) : ℕ) =
      (l[(i : ℕ)] : ℕ) := by
    unfold draws33Of smpReadTable
    rw [e, harr _ hq]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Fin.is_lt, ↓reduceDIte]
  show m _ = some (.word (BitVec.ofNat _ _))
  rw [hv]
  exact harr _ hq

public theorem draws33Of_smpReadTable (ctx : Section74Context n) (u : Draws33 ctx)
    {m : Mem (wordWidth 96 n)} (h : DrawsAt33 ctx u m) (z : Fin n) :
    draws33Of (smpReadTable m (lay33Draws n) 1 (ctx.Δ ^ 2) z) = u := by
  funext i
  have fit : n < 2 ^ wordWidth 96 n := lay31_n_lt n
  have e : ((finProdFinEquiv ((0 : Fin 1), i) : Fin (1 * ctx.Δ ^ 2)) : ℕ) = i := by
    simp [finProdFinEquiv_apply_val]
  unfold draws33Of smpReadTable
  rw [e, h.2 i]
  have hlt : (u i : ℕ) < 2 ^ wordWidth 96 n := lt_trans (u i).isLt fit
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Fin.is_lt, ↓reduceDIte]

end Prologue

section Cont
variable {n : ℕ}

public theorem mn34_rest_free {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds33 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) (L : StaticData74 n) (hn : 0 < n) (hΔ : (main34Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main34Ctx point L).rounds * ((2 * (main34Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main34Ctx point L) L t
      (max (main34Ctx point L).E (L.smallEccMax (main34Ctx point L).graph (main34Ctx point L).Δ))
      σ1.memory) (z : Fin n) :
    Stg31ContFree cont34Rest σ1 128 (lay31Draws n) 1 ((main34Ctx point L).Δ ^ 2) n z
      (UDG.Spec.exactDiameter point)
      (fun U ↦ cont34Cost (Kof n) cg (main34Ctx point L) L t (draws33Of U)) := by
  intro l out hlen inv
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (main34Ctx point L) (by have := delta_le_of_sq_le hΔ; omega)
  have eq : lay31Draws n = segBase n 27 := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e33 : lay33Draws n = lay31Draws n := rfl

  have F1 : FrameOn (mn31W n) σ1.memory out.memory := by
    intro a fa wa
    unfold mn31W at wa
    exact inv.frame a fa (by omega) (by omega) (by omega) (by rw [hlen]; omega)
  have B1 := mn31_base_frame base F1 fun a h ↦ h
  have D1 := drawsAt34_of_smpArray (main34Ctx point L) cap inv.arr hlen z

  obtain ⟨k1, s1, e1, clean, F2, hk1⟩ :=
    fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1 (fun _ ↦ false) 0 out rfl
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2
  obtain ⟨h0, h1⟩ := main74_ans_le st
  have nl := lay31_n_lt n
  have RS : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main34Ctx point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main34Ctx point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (main34Ctx point L).E (L.smallEccMax (main34Ctx point L).graph (main34Ctx point L).Δ))
      s1.memory :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩
  obtain ⟨k2, s2, e2, cell, -, -, hk2⟩ := hspec bfs74_seeds hT bfsReady74_ansFrame
    (main34Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ s1.memory hn rfl (by omega) hΔ RS
    (fun _ ↦ false) 0 s1 rfl
  have val := exactDiameter_eq_answerAfter74 point (L.E (UDG.Spec.unitDiskGraph point))
    (p34Delta n) st
  refine ⟨k1 + (k2 + (2 + 1)), ?_, fun suffix ↦ ?_⟩
  · unfold cont34Cost loop33Charge
    have hk : k1 + (k2 + (2 + 1)) ≤ (∑ j : Fin (main34Ctx point L).rounds,
        (if (j : ℕ) < (main34Ctx point L).activeRounds then round33Charge (Kof n) cg
          (main34Ctx point L) L t (draws33Of (smpReadTable out.memory (lay33Draws n) 1
            ((main34Ctx point L).Δ ^ 2) z)) j else 0)) +
        (cg * ((main34Ctx point L).activeRounds + 1) + (23 * n + 24)) := by omega
    have hk' := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hk' ⊢
    exact hk'
  · rw [val]
    unfold cont34Rest
    exact Exec.seqNormal (e1.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (Exec.seqNormal (e2.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
        (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 nl)))

public theorem mn34_stage {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds33 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main34At point σ0 L) (z : Fin n)
    (t : Fin (table74Len (main34Ctx point L)) → Bool) (tape : BitTape) (k : ℕ)
    (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ σ1 : Store (wordWidth 96 n),
      (∀ tape', Exec tape' draws34Prologue final 0 16 (.normal σ1 0)) ∧
      Stg31DrawReady σ1 128 n (lay31D n) (lay31Draws n) (1 * (main34Ctx point L).Δ ^ 2) ∧
      Stg31ContFree cont34Rest σ1 128 (lay31Draws n) 1 ((main34Ctx point L).Δ ^ 2) n z
        (UDG.Spec.exactDiameter point)
        (fun U ↦ cont34Cost (Kof n) cg (main34Ctx point L) L t (draws33Of U)) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨st, rd, ans, bits⟩ := sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  have frame := bernFamilyProgram_frame pos le fits apart room M.bern run
  have dirX : Dir31Extra final.memory n :=
    Dir31Extra.of_frameOn M.extra frame (fun i l u h ↦ by
      have tv : regionBase n .table = 2 * seg n := rfl
      have low := low_le_seg n
      have e : low74Sampler = 32 := rfl
      rcases h with h | ⟨h, -⟩ <;> omega) (by omega)
  have base : Base31 (main34Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  obtain ⟨k', σ1, e, hk, hm⟩ := draws34Prologue_spec (K := (main34Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3 tape 0 final rfl
  subst hk
  have F : FrameOn (mn31W n) final.memory σ1.memory := by
    rw [hm]; exact draws34Mem_frame _ _
  have base1 := mn31_base_frame base F fun a h ↦ h
  refine ⟨σ1, fun tape' ↦ e.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), ?_,
    mn34_rest_free hspec hT point L pos le t base1 z⟩
  rw [one_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hm]; unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 129) = _
    rw [hm]; unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 131) = _
    rw [hm]; unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 132) = _
    rw [hm]; unfold draws34Mem
    exact cellUpdate_same _ _ _

public theorem mn34_count_eq {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main34At point σ0 L) :
    1 * (main34Ctx point L).Δ ^ 2 = p34Rho n ∧ Holds σ0.memory dir74Rho (p34Rho n) := by
  obtain ⟨h, e⟩ := M.rho_cell
  exact ⟨by rw [one_mul, e], h⟩

public theorem mn34_sampler_hyps (ctx : Section74Context n) (hn : 0 < n) (hΔ : ctx.Δ ^ 2 ≤ n) :
    128 + 5 ≤ lay31Draws n ∧ lay31Draws n + 1 * ctx.Δ ^ 2 < 2 ^ wordWidth 96 n ∧
      lay31D n < wordWidth 96 n ∧ n ≤ 2 ^ lay31D n := by
  obtain ⟨hq, -, hbw, -, -⟩ := lay31_sampler_hyps (n := n) (C := 128) (by unfold cstackBase; omega) hn
  have cap := drawsAt33_cap ctx (by have := delta_le_of_sq_le hΔ; omega)
  have t37 := dr_top n
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e33 : lay33Draws n = lay31Draws n := rfl
  have hD : lay31D n ≤ lay31Bits n := Nat.clog_mono_right 2 (by omega)
  refine ⟨hq, by omega, by omega, Nat.le_pow_clog (by norm_num) n⟩

public theorem mn34_mainPath {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds33 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main34At point σ0 L) :
    (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤
        (k0 : ℝ≥0∞) + (33 * (table74Len (main34Ctx point L) : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) ((main34Ctx point L).Δ ^ 2) +
            ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
              (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) *
                ENNReal.ofReal (uavg (fun u : Draws33 (main34Ctx point L) ↦
                  cont34Cost (Kof n) cg (main34Ctx point L) L t u))) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main34Ctx point L) pos le
  obtain ⟨F1, F2, F5, -, ex⟩ := stg31_mainPath init σ0 main34Prefix main34Full
    cont34 draws34Prologue cont34Rest k0 0 16 prefixRun pos le fits apart room M.bern
    (compose_seq_prefix_bernFamily prefixRun) (Cs := 128) (R := 1)
    (S := (main34Ctx point L).Δ ^ 2) pos hbw hMb hq hfit (stg31_composeNext_seq _ _ _)
    (UDG.Spec.exactDiameter point) ⟨0, pos⟩
    (fun t U ↦ cont34Cost (Kof n) cg (main34Ctx point L) L t (draws33Of U))
    (fun t U ↦ cont34Cost_nonneg _ _ _ _ _ _)
    (fun t tape k final cursor run table ↦
      mn34_stage hspec hT point M ⟨0, pos⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  have e : ∀ t : Fin (table74Len (main34Ctx point L)) → Bool,
      uavg (fun U : Fin 1 → Fin ((main34Ctx point L).Δ ^ 2) → Fin n ↦
        cont34Cost (Kof n) cg (main34Ctx point L) L t (draws33Of U)) =
      uavg (fun u : Draws33 (main34Ctx point L) ↦
        cont34Cost (Kof n) cg (main34Ctx point L) L t u) :=
    fun t ↦ uavg_draws33Of (fun u ↦ cont34Cost (Kof n) cg (main34Ctx point L) L t u)
  simp only [e, one_mul, Nat.cast_zero, add_zero] at ex
  exact ex

end Cont

section Split

public theorem mn34_drawCost_le {n : ℕ} (hn : 0 < n) (K : ℕ) :
    stg31DrawCost n (lay31D n) K ≤ (draw33Nat n K : ℝ≥0∞) := by
  have h2 : 2 ^ lay31D n ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h1
      have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      obtain ⟨d, hd⟩ : ∃ d, Nat.clog 2 n = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
      rw [hd] at hp
      simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at hp
      unfold lay31D
      rw [hd, pow_succ]
      omega
    · have e : n = 1 := by omega
      subst e
      unfold lay31D
      simp
  have hX : (2 : ℝ≥0∞) ^ lay31D n / (n : ℝ≥0∞) ≤ 2 :=
    ENNReal.div_le_of_le_mul (by exact_mod_cast h2)
  unfold stg31DrawCost draw33Nat
  calc _ ≤ (K : ℝ≥0∞) * (14 * ((lay31D n : ℝ≥0∞) * 2)) + ((28 * K + 3 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = _ := by push_cast; ring

public theorem mn34_sum_split {n : ℕ} (hn : 0 < n) (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℕ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont34Cost K cg ctx L t u)) =
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop33Charge K cg ctx L t u : ℕ) : ℝ))) +
      ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have e : ∀ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont34Cost K cg ctx L t u)) =
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop33Charge K cg ctx L t u : ℕ) : ℝ))) +
          ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
    intro t
    have h0 : 0 ≤ uavg (fun u : Draws33 ctx ↦ ((loop33Charge K cg ctx L t u : ℕ) : ℝ)) := by
      have := uavg_mono (f := fun _ : Draws33 ctx ↦ (0 : ℝ))
        (g := fun u : Draws33 ctx ↦ ((loop33Charge K cg ctx L t u : ℕ) : ℝ))
        (fun _ ↦ Nat.cast_nonneg _)
      rwa [uavg_const] at this
    unfold cont34Cost
    rw [uavg_add, uavg_const, ENNReal.ofReal_add h0 (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn34_mainPath_split {n : ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds33 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main34At point σ0 L) :
    (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main34Ctx point L) + 1) + 16 +
            draw33Nat n ((main34Ctx point L).Δ ^ 2) +
            (cg * ((main34Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
            (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main34Ctx point L) ↦
                ((loop33Charge (Kof n) cg (main34Ctx point L) L t u : ℕ) : ℝ))) := by
  obtain ⟨F1, F2, F5, ex⟩ := mn34_mainPath hspec hT point init prefixRun M
  obtain ⟨pos, -⟩ := M.sampler
  refine ⟨F1, F2, F5, ex.trans ?_⟩
  set ctx := main34Ctx point L with hctx
  have split := mn34_sum_split pos (Kof n) cg ctx L (ctx.Δ ^ 2)
  have hdraw := mn34_drawCost_le pos (ctx.Δ ^ 2)
  set Sl := ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
    (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop33Charge (Kof n) cg ctx L t u : ℕ) : ℝ)))
    with hSl
  have split' : ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont34Cost (Kof n) cg ctx L t u)) =
      Sl + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := split
  rw [split']
  calc (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) (ctx.Δ ^ 2) +
          (Sl + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞)))
      ≤ (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + (draw33Nat n (ctx.Δ ^ 2) : ℝ≥0∞) +
          (Sl + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞))) := by
        gcongr
    _ = ((k0 + (33 * table74Len ctx + 1) + 16 + draw33Nat n (ctx.Δ ^ 2) +
          (cg * (ctx.activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) + Sl := by
        push_cast; ring

end Split

section Final

public theorem main34Full_cases {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds33 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    {n : ℕ} (point : Input n) :
    (Early34 point ∧
      (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤ earlySteps34 n) ∨
    (¬ Early34 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main34At point σ0 L ∧ k0 ≤ prefixSteps34 n ∧
      (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main34Ctx point L) + 1) + 16 +
            draw33Nat n ((main34Ctx point L).Δ ^ 2) +
            (cg * ((main34Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
            (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main34Ctx point L) ↦
                ((loop33Charge (Kof n) cg (main34Ctx point L) L t u : ℕ) : ℝ)))) := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main34_cases cont34 point init with h | ⟨ne, k0, σ0, L, run, M, hk0⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, mn34_mainPath_split hspec hT point init run M⟩

public theorem main34Full_cases_concrete (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cg : ℕ, cgDrv33 ≤ cg → ∀ {n : ℕ} (point : Input n),
    (Early34 point ∧
      (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤ earlySteps34 n) ∨
    (¬ Early34 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main34At point σ0 L ∧ k0 ≤ prefixSteps34 n ∧
      (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) ∧
      expectedSteps main34Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main34Ctx point L) + 1) + 16 +
            draw33Nat n ((main34Ctx point L).Δ ^ 2) +
            (cg * ((main34Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
            (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main34Ctx point L) ↦
                ((loop33Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) cg
                  (main34Ctx point L) L t u : ℕ) : ℝ)))) := by
  obtain ⟨C, C1, hC, hC1, h⟩ := rounds33_constants ε hε
  exact ⟨C, C1, hC, hC1, fun cg hcg n point ↦
    main34Full_cases (h cg hcg).2 (queryConsts74_T _ C C1 ε) point⟩

public theorem main34Full_F125 {n : ℕ} (point : Input n) :
    (∀ tape steps, observe main34Full.toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ tape steps time result, observe main34Full.toProgram 96 point tape steps =
      .returned result time → result = UDG.Spec.exactDiameter point) ∧
    (∀ᵐ tape ∂fairTape, Returns main34Full.toProgram 96 point tape) := by
  obtain ⟨C, C1, -, -, h⟩ := main34Full_cases_concrete 1 one_pos
  rcases h cgDrv33 le_rfl point with ⟨-, F1, F2, F5, -⟩ | ⟨-, -, -, -, -, -, F1, F2, F5, -⟩
  · exact ⟨F1, F2, F5⟩
  · exact ⟨F1, F2, F5⟩

public theorem main34Full_expected_finite (n : ℕ) (point : Input n) :
    expectedSteps main34Full.toProgram 96 n point < ⊤ := by
  obtain ⟨C, C1, -, -, h⟩ := main34Full_cases_concrete 1 one_pos
  rcases h cgDrv33 le_rfl point with ⟨-, -, -, -, ex⟩ | ⟨-, k0, σ0, L, -, -, -, -, -, ex⟩
  · exact lt_of_le_of_lt ex (ENNReal.natCast_lt_top _)
  · refine lt_of_le_of_lt ex (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ?_⟩)
    refine ENNReal.sum_lt_top.mpr fun t _ ↦ ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt ((Finset.single_le_sum
      (f := fun t : Fin (table74Len (main34Ctx point L)) → Bool ↦
        ∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j))
      (fun _ _ ↦ zero_le) (mem_univ t)).trans
        (stg31_bernMass_eq_one n _ _).le) ENNReal.one_lt_top

end Final

end BeyondImp034Stage

#print axioms BeyondImp034Stage.uavg_draws33Of
#print axioms BeyondImp034Stage.cont34Cost_nonneg
#print axioms BeyondImp034Stage.draws34Prologue_spec
#print axioms BeyondImp034Stage.draws34Mem_frame
#print axioms BeyondImp034Stage.drawsAt34_of_smpArray
#print axioms BeyondImp034Stage.draws33Of_smpReadTable
#print axioms BeyondImp034Stage.mn34_rest_free
#print axioms BeyondImp034Stage.mn34_stage
#print axioms BeyondImp034Stage.mn34_count_eq
#print axioms BeyondImp034Stage.mn34_sampler_hyps
#print axioms BeyondImp034Stage.mn34_mainPath
#print axioms BeyondImp034Stage.mn34_drawCost_le
#print axioms BeyondImp034Stage.mn34_sum_split
#print axioms BeyondImp034Stage.mn34_mainPath_split
#print axioms BeyondImp034Stage.main34Full_cases
#print axioms BeyondImp034Stage.main34Full_cases_concrete
#print axioms BeyondImp034Stage.main34Full_F125
#print axioms BeyondImp034Stage.main34Full_expected_finite
