module

public import BeyondImp036StageAudit
public import BeyondImp037PrefixAudit
public import BeyondImp037WrapAudit
public import ImprovedTarget19

set_option autoImplicit false

namespace BeyondImp037Stage

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp035Spec BeyondImp035Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035Readout BeyondImp035Small
  BeyondImp034Stage BeyondImp036Param BeyondImp036Driver BeyondImp036Wrap
  BeyondImp037Param BeyondImp037Prefix BeyondImp037Driver BeyondImp037Wrap BeyondImp037Ledger
  BeyondImp037Total BeyondImp037Small BeyondImp037ConvCharge
open scoped ENNReal

@[expose] public def cont37Rest : Stmt :=
  .seq fillPos31 (.seq rounds37 main74Ret)

@[expose] public def cont37 : Stmt :=
  .seq draws34Prologue (.seq (smpPreDrawProgram 128) cont37Rest)

@[expose] public def main37Full : Stmt := main37 cont37

@[expose] public def stageSkeleton37 (patch sm drv : Stmt) : Stmt :=
  .seq (prefixWith patch sm)
    (.seq (bernFamilyProgram low74Sampler)
      (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
        (.seq fillPos31 (.seq (rounds31Of drv) main74Ret)))))

public theorem main36Full_eq_skeleton37 :
    BeyondImp036Stage.main36Full = stageSkeleton37 (pr36Patch 128) small35 round36Driver := rfl

public theorem main37Full_eq_skeleton37 :
    main37Full = stageSkeleton37 (pr37Patch 128) small37 round37Driver := rfl

public theorem stageSkeleton36_eq_37 (drv : Stmt) :
    BeyondImp036Stage.stageSkeleton36 (p36DeltaProgram 128) drv =
      stageSkeleton37 (pr36Patch 128) small35 drv := rfl

public theorem round36_round37_driver_eq :
    round36Driver = .seq (BeyondImp033Views.round33Views bfs74)
      (.seq (BeyondImp036Sparse.sparseCache36 bfs74) (.seq rdInit
        (.seq (whileCell 179 (BeyondImp035Driver31.dr35Body (BeyondImp036Piece.piece36 bfs74)))
          dr31Handoff))) ∧
    round37Driver = .seq (BeyondImp037Views.round37Views bfs74)
      (.seq (BeyondImp037Sparse.sparseCache37 bfs74) (.seq rdInit
        (.seq (whileCell 179 (BeyondImp035Driver31.dr35Body (BeyondImp037Piece.piece37 bfs74)))
          dr31Handoff))) ∧
    BeyondImp037Sparse.sparseCache37 bfs74 = BeyondImp036Sparse.sparseCache36 bfs74 :=
  ⟨rfl, rfl, rfl⟩

section Costs
variable {n : ℕ}

@[expose] public def Rounds37ChargedAt (Kof : ℕ → RoundConsts74) (cS cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
    MemSpec rounds37 m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (loop31Writes n) m m' ∧
      k ≤ loop37Cost (Kof n) cS cg ctx L u

public theorem rounds37_chargedAt {cgP cg : ℕ} (hcg : convCoef37 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds37ChargedAt (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
      (cgStar36 cgP) cg :=
  fun ctx L raw u j0 ans0 m ↦
    rounds37_charged hcg h16 rep Cpos C1pos lin bfs74_seeds bfsReady74_ansFrame ctx L raw u j0
      ans0 m

@[expose] public noncomputable def cont37Cost (K : RoundConsts74) (cS cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) : ℝ :=
  (loop37Cost K cS cg ctx L u : ℝ) + ((23 * n + 24 : ℕ) : ℝ)

public theorem cont37Cost_nonneg (K : RoundConsts74) (cS cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) : 0 ≤ cont37Cost K cS cg ctx L u := by
  unfold cont37Cost; positivity

end Costs

public theorem mn37_join {n w : ℕ} (point : Input n) (L : StaticData74 n) {m : Mem w}
    (st : Static74 m (main37Ctx point L) L) :
    UDG.Spec.exactDiameter point =
        ((answerAfter35 (main37Ctx point L) L
          (max (main37Ctx point L).E
            (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
          (main37Ctx point L).activeRounds : ℕ) : ℕ∞) ∧
      answerAfter35 (main37Ctx point L) L
          (max (main37Ctx point L).E
            (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
          (main37Ctx point L).activeRounds =
        max (main37Ctx point L).E
          (max (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ)
            (largeEccMax35 (main37Ctx point L) L)) := by
  have val := exactDiameter_eq_answerAfter35 point (L.E (UDG.Spec.unitDiskGraph point))
    (p37Delta n) st
  obtain ⟨hc, -, hclose⟩ := st.small_hyps
  have he := ediam_eq35 (main37Ctx point L) L hc hclose
  rw [← st.E_eq] at he
  refine ⟨val, ?_⟩
  have e := (ediam_eq_answerAfter35 st).symm.trans he
  exact_mod_cast e

section Cont
variable {n : ℕ}

public theorem mn37_rest_free {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main37Ctx point L) L t
      (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      σ1.memory) (z : Fin n) :
    Stg31ContFree cont37Rest σ1 128 (lay31Draws n) 1 ((main37Ctx point L).Δ ^ 2) n z
      (UDG.Spec.exactDiameter point)
      (fun U ↦ cont37Cost (Kof n) cS cg (main37Ctx point L) L (draws33Of U)) := by
  intro l out hlen inv
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (main37Ctx point L) (by have := delta_le_of_sq_le hΔ; omega)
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
  have D1 := drawsAt34_of_smpArray (main37Ctx point L) cap inv.arr hlen z

  obtain ⟨k1, s1, e1, clean, F2, hk1⟩ :=
    fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1 (fun _ ↦ false) 0 out rfl
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2

  obtain ⟨val, join⟩ := mn37_join point L st
  obtain ⟨h0, h1'⟩ := main35_ans_le st
  have h1 : answerAfter35 (main37Ctx point L) L
      (max (main37Ctx point L).E
        (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      (main37Ctx point L).activeRounds ≤ n := join ▸ h1'
  have nl := lay31_n_lt n
  have RS : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main37Ctx point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      s1.memory :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩

  obtain ⟨k2, s2, e2, cell, -, -, hk2⟩ := hspec (main37Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _
    s1.memory h32 rfl (by omega) hΔ RS (fun _ ↦ false) 0 s1 rfl
  refine ⟨k1 + (k2 + (2 + 1)), ?_, fun suffix ↦ ?_⟩
  · unfold cont37Cost
    have hk : k1 + (k2 + (2 + 1)) ≤ loop37Cost (Kof n) cS cg (main37Ctx point L) L
        (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main37Ctx point L).Δ ^ 2) z)) +
        (23 * n + 24) := by omega
    have hk' := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hk' ⊢
    exact hk'
  · rw [val]
    unfold cont37Rest
    exact Exec.seqNormal (e1.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (Exec.seqNormal (e2.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
        (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 nl)))

public theorem mn37_stage {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main37At point σ0 L) (z : Fin n)
    (t : Fin (table74Len (main37Ctx point L)) → Bool) (tape : BitTape) (k : ℕ)
    (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ σ1 : Store (wordWidth 96 n),
      (∀ tape', Exec tape' draws34Prologue final 0 16 (.normal σ1 0)) ∧
      Stg31DrawReady σ1 128 n (lay31D n) (lay31Draws n) (1 * (main37Ctx point L).Δ ^ 2) ∧
      Stg31ContFree cont37Rest σ1 128 (lay31Draws n) 1 ((main37Ctx point L).Δ ^ 2) n z
        (UDG.Spec.exactDiameter point)
        (fun U ↦ cont37Cost (Kof n) cS cg (main37Ctx point L) L (draws33Of U)) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h32 : 32 ≤ n := M.driver.1
  obtain ⟨st, rd, ans, bits⟩ := sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  have frame := bernFamilyProgram_frame pos le fits apart room M.bern run
  have dirX : Dir31Extra final.memory n :=
    Dir31Extra.of_frameOn M.extra frame (fun i l u h ↦ by
      have tv : regionBase n .table = 2 * seg n := rfl
      have low := low_le_seg n
      have e : low74Sampler = 32 := rfl
      rcases h with h | ⟨h, -⟩ <;> omega) (by omega)
  have base : Base31 (main37Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  obtain ⟨k', σ1, e, hk, hm⟩ := draws34Prologue_spec (K := (main37Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3 tape 0 final rfl
  subst hk
  have F : FrameOn (mn31W n) final.memory σ1.memory := by
    rw [hm]; exact draws34Mem_frame _ _
  have base1 := mn31_base_frame base F fun a h ↦ h
  refine ⟨σ1, fun tape' ↦ e.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), ?_,
    mn37_rest_free hspec point L h32 le t base1 z⟩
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

public theorem mn37_count_eq {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    1 * (main37Ctx point L).Δ ^ 2 = p37Rho n ∧ Holds σ0.memory dir74Rho (p37Rho n) := by
  obtain ⟨h, e⟩ := M.rho_cell
  exact ⟨by rw [one_mul, e], h⟩

public theorem mn37_mainPath {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main37At point σ0 L) :
    (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤
        (k0 : ℝ≥0∞) + (33 * (table74Len (main37Ctx point L) : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) ((main37Ctx point L).Δ ^ 2) +
            ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
              (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) *
                ENNReal.ofReal (uavg (fun u : Draws33 (main37Ctx point L) ↦
                  cont37Cost (Kof n) cS cg (main37Ctx point L) L u))) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main37Ctx point L) pos le
  obtain ⟨F1, F2, F5, -, ex⟩ := stg31_mainPath init σ0 main37Prefix main37Full
    cont37 draws34Prologue cont37Rest k0 0 16 prefixRun pos le fits apart room M.bern
    (compose_seq_prefix_bernFamily prefixRun) (Cs := 128) (R := 1)
    (S := (main37Ctx point L).Δ ^ 2) pos hbw hMb hq hfit (stg31_composeNext_seq _ _ _)
    (UDG.Spec.exactDiameter point) ⟨0, pos⟩
    (fun _ U ↦ cont37Cost (Kof n) cS cg (main37Ctx point L) L (draws33Of U))
    (fun _ U ↦ cont37Cost_nonneg _ _ _ _ _ _)
    (fun t tape k final cursor run table ↦
      mn37_stage hspec point M ⟨0, pos⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  have e : uavg (fun U : Fin 1 → Fin ((main37Ctx point L).Δ ^ 2) → Fin n ↦
        cont37Cost (Kof n) cS cg (main37Ctx point L) L (draws33Of U)) =
      uavg (fun u : Draws33 (main37Ctx point L) ↦
        cont37Cost (Kof n) cS cg (main37Ctx point L) L u) :=
    uavg_draws33Of (fun u ↦ cont37Cost (Kof n) cS cg (main37Ctx point L) L u)
  simp only [e, one_mul, Nat.cast_zero, add_zero] at ex
  exact ex

end Cont

section Split

public theorem mn37_sum_split {n : ℕ} (hn : 0 < n) (K : RoundConsts74) (cS cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℕ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont37Cost K cS cg ctx L u)) =
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop37Cost K cS cg ctx L u : ℕ) : ℝ))) +
      ((23 * n + 24 : ℕ) : ℝ≥0∞) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have e : ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont37Cost K cS cg ctx L u)) =
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop37Cost K cS cg ctx L u : ℕ) : ℝ))) +
        ((23 * n + 24 : ℕ) : ℝ≥0∞) := by
    have h0 : 0 ≤ uavg (fun u : Draws33 ctx ↦ ((loop37Cost K cS cg ctx L u : ℕ) : ℝ)) := by
      have := uavg_mono (f := fun _ : Draws33 ctx ↦ (0 : ℝ))
        (g := fun u : Draws33 ctx ↦ ((loop37Cost K cS cg ctx L u : ℕ) : ℝ))
        (fun _ ↦ Nat.cast_nonneg _)
      rwa [uavg_const] at this
    unfold cont37Cost
    rw [uavg_add, uavg_const, ENNReal.ofReal_add h0 (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn37_mainPath_split {n : ℕ} {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main37At point σ0 L) :
    (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main37Ctx point L) + 1) + 16 +
            draw33Nat n ((main37Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
            (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main37Ctx point L) ↦
                ((loop37Cost (Kof n) cS cg (main37Ctx point L) L u : ℕ) : ℝ))) := by
  obtain ⟨F1, F2, F5, ex⟩ := mn37_mainPath hspec point init prefixRun M
  obtain ⟨pos, -⟩ := M.sampler
  refine ⟨F1, F2, F5, ex.trans ?_⟩
  set ctx := main37Ctx point L with hctx
  have split := mn37_sum_split pos (Kof n) cS cg ctx L (ctx.Δ ^ 2)
  have hdraw := mn34_drawCost_le pos (ctx.Δ ^ 2)
  set Sl := ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
    (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop37Cost (Kof n) cS cg ctx L u : ℕ) : ℝ)))
    with hSl
  have split' : ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont37Cost (Kof n) cS cg ctx L u)) =
      Sl + ((23 * n + 24 : ℕ) : ℝ≥0∞) := split
  rw [split']
  calc (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) (ctx.Δ ^ 2) +
          (Sl + ((23 * n + 24 : ℕ) : ℝ≥0∞)))
      ≤ (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + (draw33Nat n (ctx.Δ ^ 2) : ℝ≥0∞) +
          (Sl + ((23 * n + 24 : ℕ) : ℝ≥0∞))) := by
        gcongr
    _ = ((k0 + (33 * table74Len ctx + 1) + 16 + draw33Nat n (ctx.Δ ^ 2) +
          (23 * n + 24) : ℕ) : ℝ≥0∞) + Sl := by
        push_cast; ring

end Split

section Final

public theorem main37Full_cases {Kof : ℕ → RoundConsts74} {cS cg : ℕ}
    (hspec : Rounds37ChargedAt Kof cS cg) {n : ℕ} (point : Input n) :
    (Early37 point ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main37At point σ0 L ∧ k0 ≤ prefixSteps37 n ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main37Ctx point L) + 1) + 16 +
            draw33Nat n ((main37Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
            (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main37Ctx point L) ↦
                ((loop37Cost (Kof n) cS cg (main37Ctx point L) L u : ℕ) : ℝ)))) := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main37_cases cont37 point init with h | ⟨ne, k0, σ0, L, run, M, hk0⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, mn37_mainPath_split hspec point init run M⟩

public theorem main37Full_cases_concrete (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cgP cg : ℕ, convCoef37 ≤ cgP → 16 ≤ cg →
    ∀ {n : ℕ} (point : Input n),
    (Early37 point ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main37At point σ0 L ∧ k0 ≤ prefixSteps37 n ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main37Ctx point L) + 1) + 16 +
            draw33Nat n ((main37Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
            (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main37Ctx point L) ↦
                ((loop37Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg
                  (main37Ctx point L) L u : ℕ) : ℝ)))) := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun cgP cg hcgP h16 n point ↦
    main37Full_cases (rounds37_chargedAt hcgP h16 rep Cpos.le C1pos lin) point⟩

public theorem main37Full_F125 {n : ℕ} (point : Input n) :
    (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
      .returned result time → result = UDG.Spec.exactDiameter point) ∧
    (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) := by
  obtain ⟨C, C1, -, -, h⟩ := main37Full_cases_concrete 1 one_pos
  rcases h cgP37 16 cgS37_facts.2.1 le_rfl point with
      ⟨-, F1, F2, F5, -⟩ | ⟨-, -, -, -, -, -, F1, F2, F5, -⟩
  · exact ⟨F1, F2, F5⟩
  · exact ⟨F1, F2, F5⟩

public theorem main37Full_expected_finite (n : ℕ) (point : Input n) :
    expectedSteps main37Full.toProgram 96 n point < ⊤ := by
  obtain ⟨C, C1, -, -, h⟩ := main37Full_cases_concrete 1 one_pos
  rcases h cgP37 16 cgS37_facts.2.1 le_rfl point with
      ⟨-, -, -, -, ex⟩ | ⟨-, k0, σ0, L, -, -, -, -, -, ex⟩
  · exact lt_of_le_of_lt ex (ENNReal.natCast_lt_top _)
  · refine lt_of_le_of_lt ex (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ?_⟩)
    refine ENNReal.sum_lt_top.mpr fun t _ ↦ ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt ((Finset.single_le_sum
      (f := fun t : Fin (table74Len (main37Ctx point L)) → Bool ↦
        ∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j))
      (fun _ _ ↦ zero_le) (mem_univ t)).trans
        (stg31_bernMass_eq_one n _ _).le) ENNReal.one_lt_top

end Final

section Ledger

public theorem mn37_ledger_le {n : ℕ} (K : RoundConsts74) (cS cg : ℕ) {point : Input n}
    {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n} (M : Main37At point σ0 L) :
    ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
        (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) *
          ENNReal.ofReal (uavg (fun u : Draws33 (main37Ctx point L) ↦
            ((loop37Cost K cS cg (main37Ctx point L) L u : ℕ) : ℝ))) ≤
      ENNReal.ofReal (((cg * ((main37Ctx point L).activeRounds + 1) : ℕ) : ℝ) +
        2 * ledgerBound37 K cS 2 (main37Ctx point L) L) := by
  obtain ⟨pos, -⟩ := M.sampler
  have hΔ : 1 ≤ (main37Ctx point L).Δ := by
    have h25 := M.driver.2.2.1
    omega
  exact loop37Cost_expect_le K cS cg (main37Ctx point L) L pos hΔ M.boundary M.static.valid
    ((main37Ctx point L).Δ ^ 2)

public theorem mn37_ledger_nonneg {n : ℕ} (K : RoundConsts74) (cS cg : ℕ) {point : Input n}
    {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n} (M : Main37At point σ0 L) :
    0 ≤ ((cg * ((main37Ctx point L).activeRounds + 1) : ℕ) : ℝ) +
      2 * ledgerBound37 K cS 2 (main37Ctx point L) L := by
  obtain ⟨pos, -⟩ := M.sampler
  have hΔ : 1 ≤ (main37Ctx point L).Δ := by
    have h25 := M.driver.2.2.1
    omega
  have : Nonempty (Draws33 (main37Ctx point L)) := ⟨fun _ ↦ ⟨0, pos⟩⟩
  have h := loop37Cost_uavg_le K cS cg (main37Ctx point L) L pos hΔ M.boundary M.static.valid
  have h0 : 0 ≤ uavg (fun u : Draws33 (main37Ctx point L) ↦
      (loop37Cost K cS cg (main37Ctx point L) L u : ℝ)) := by
    have := uavg_mono (f := fun _ : Draws33 (main37Ctx point L) ↦ (0 : ℝ))
      (g := fun u : Draws33 (main37Ctx point L) ↦
        (loop37Cost K cS cg (main37Ctx point L) L u : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)
    rwa [uavg_const] at this
  linarith

public theorem main37Full_cases_ledger (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cgP cg : ℕ, convCoef37 ≤ cgP → 16 ≤ cg →
    ∀ {n : ℕ} (point : Input n),
    (Early37 point ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main37At point σ0 L ∧ k0 ≤ prefixSteps37 n ∧
      (∀ tape steps, observe main37Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main37Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main37Full.toProgram 96 point tape) ∧
      expectedSteps main37Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main37Ctx point L) + 1) + 16 +
            draw33Nat n ((main37Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (((cg * ((main37Ctx point L).activeRounds + 1) : ℕ) : ℝ) +
            2 * ledgerBound37 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) 2
              (main37Ctx point L) L)) := by
  obtain ⟨C, C1, hC, hC1, h⟩ := main37Full_cases_concrete ε hε
  refine ⟨C, C1, hC, hC1, fun cgP cg hcgP h16 n point ↦ ?_⟩
  rcases h cgP cg hcgP h16 point with h | ⟨ne, k0, σ0, L, M, hk0, F1, F2, F5, ex⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, F1, F2, F5,
      ex.trans (add_le_add le_rfl (mn37_ledger_le _ _ cg M))⟩

end Ledger

end BeyondImp037Stage

namespace BeyondImp037Thm

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp034Stage BeyondImp035Small BeyondImp035Partition BeyondImp036Param BeyondImp036Driver
  BeyondImp036Wrap BeyondImp037Param BeyondImp037Prefix BeyondImp037Driver BeyondImp037Wrap
  BeyondImp037Ledger BeyondImp037Total BeyondImp037SmallBridge BeyondImp037SmPiece
  BeyondImp037Stage
open scoped ENNReal

public theorem final37_program_eq :
    main37Full.toProgram =
      (Stmt.seq main37Prefix (.seq (bernFamilyProgram low74Sampler)
        (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
          (.seq fillPos31 (.seq (rounds31Of (round37DriverOf
            (BeyondImp037Views.round37Views bfs74) bfs74 (BeyondImp037Piece.piece37 bfs74)))
            main74Ret)))))).toProgram :=
  rfl

public theorem prefixSteps37_eq_shape (n : ℕ) :
    prefixSteps37 n = prefixShape37 (pr37SmallStepsOf cSm37 (p37Delta n) n) n := rfl

public theorem pr37SmallSteps_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ n : ℕ, 1 ≤ n →
      (pr37SmallStepsOf cSm37 (p37Delta n) n : ℝ) ≤ Cs * (n : ℝ) ^ ((17 : ℝ) / 9 + ε) := by
  obtain ⟨Cb, Cb0, hb⟩ := pf37_bdP_asymptotic hε
  have a1 : (1 : ℝ) ≤ (17 : ℝ) / 9 + ε := by linarith [show (1 : ℝ) ≤ 17 / 9 by norm_num]
  have c0 : (0 : ℝ) ≤ (cSm37 : ℝ) := Nat.cast_nonneg _
  have K0 : 0 ≤ (cSm37 : ℝ) * 3220 * Cb + 115 := by positivity
  refine ⟨((cSm37 : ℝ) * 3220 * Cb + 115) * (2 : ℝ) ^ ((17 : ℝ) / 9 + ε), by positivity,
    fun n hn ↦ ?_⟩
  refine BeyondImp036Asymp.as36_succ_to_n (by linarith) K0 hn ?_
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le x1 a1
    rwa [Real.rpow_one] at this
  have h1 := hb n
  have e : pr37SmallStepsOf cSm37 (p37Delta n) n =
      cSm37 * (3220 * ((24 * n * Nat.clog 2 (n + 2) / p37Delta n) * bfsSteps74 1 n)) +
        108 * n + 115 := rfl
  rw [e]
  generalize 24 * n * Nat.clog 2 (n + 2) / p37Delta n = B at h1 ⊢
  generalize bfsSteps74 1 n = F at h1 ⊢
  generalize ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) = W at h1 hW ⊢
  push_cast
  have m := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (cSm37 : ℝ) * 3220)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

public theorem main37Full_expected_uniform17_9 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
      expectedSteps main37Full.toProgram 96 n point ≤
        ENNReal.ofReal (C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)) := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C, C1, hC, hC1, hcases⟩ := main37Full_cases_ledger (ε / 4) hε4
  obtain ⟨Cst, hCst, hTot⟩ := as37_total hε bs74CB 1000 (cgStar36 cgP37) 2 (cgStar36 cgP37)
    hC.le hC1.le (le_refl (0 : ℝ))
  obtain ⟨Cs, hCs, hSm⟩ := pr37SmallSteps_le hε
  obtain ⟨Ce, hCe, hEarly⟩ := main37_expected_early_asymptotic hε
  have h16 : 16 ≤ cgStar36 cgP37 := by
    have e := cgS37_eq
    unfold cgS37 at e
    omega
  set a : ℝ := (17 : ℝ) / 9 + ε with ha
  have a0 : 0 ≤ a := by positivity
  refine ⟨Cst + Cs + Ce * (2 : ℝ) ^ a, by positivity, 1, fun n hn point ↦ ?_⟩
  have Z0 : 0 ≤ (n : ℝ) ^ a := by positivity
  have mono : ∀ b : ℝ, b ≤ Cst + Cs + Ce * (2 : ℝ) ^ a →
      ENNReal.ofReal (b * (n : ℝ) ^ a) ≤
        ENNReal.ofReal ((Cst + Cs + Ce * (2 : ℝ) ^ a) * (n : ℝ) ^ a) := fun b hb ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb Z0)
  have h2a : 0 ≤ Ce * (2 : ℝ) ^ a := by positivity
  rcases hcases cgP37 (cgStar36 cgP37) cgS37_facts.2.1 h16 point with
      ⟨early, -, -, -, -⟩ | ⟨-, k0, σ0, L, M, hk0, -, -, -, ex⟩
  ·
    have hE : expectedSteps main37Full.toProgram 96 n point ≤
        ENNReal.ofReal (Ce * ((n : ℝ) + 1) ^ a) := hEarly cont37 n point early
    refine hE.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) (mono (Ce * (2 : ℝ) ^ a)
      (by linarith)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (BeyondImp035Thm.succ_rpow_le_two_rpow_mul hn a0) hCe
  ·
    set cg : ℕ := cgStar36 cgP37 with hcg
    set ctx := main37Ctx point L with hctx
    set K := queryConsts74 (bfsSteps74 bs74CB) C C1 (ε / 4) n 1000 with hK
    set X := ledgerBound37 K cg 2 ctx L with hX
    set s : ℕ := pr37SmallStepsOf cSm37 (p37Delta n) n with hs
    have tot := (hTot (ε / 4) hε4.le le_rfl n hn).2 ctx L rfl rfl M.boundary s k0 hk0 X 0
      le_rfl (by rw [zero_mul])
    have hsm : (s : ℝ) ≤ Cs * (n : ℝ) ^ a := hSm n hn
    set c : ℕ := k0 + (33 * table74Len ctx + 1) + 16 + draw33Nat n (ctx.Δ ^ 2) +
      (23 * n + 24) with hc
    have tot' : (c : ℝ) + (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * X) ≤
        (Cst + Cs) * (n : ℝ) ^ a := by
      have e : (c : ℝ) + (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * X) =
          ((k0 + overhead37 cg ctx : ℕ) : ℝ) + 2 * X + 0 := by
        rw [hc]; unfold overhead37 draw33Nat; push_cast; ring
      rw [e]
      have e2 : (Cst + Cs) * (n : ℝ) ^ a = Cst * (n : ℝ) ^ a + Cs * (n : ℝ) ^ a := by ring
      rw [e2]
      linarith
    have Y0 : 0 ≤ ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * X :=
      mn37_ledger_nonneg K cg cg M
    calc expectedSteps main37Full.toProgram 96 n point
        ≤ (c : ℝ≥0∞) + ENNReal.ofReal (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * X) := ex
      _ = ENNReal.ofReal ((c : ℝ) + (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + 2 * X)) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) Y0, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((Cst + Cs) * (n : ℝ) ^ a) := ENNReal.ofReal_le_ofReal tot'
      _ ≤ _ := mono (Cst + Cs) (by linarith)

end BeyondImp037Thm

namespace BeyondImp037Thm

open UDG UDG.Spec MeasureTheory
open scoped ENNReal

public theorem exactDiameterLasVegas17_9 :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε))) :=
  ⟨BeyondImp037Stage.main37Full.toProgram, 96, by norm_num,
    fun _ point ↦ (BeyondImp037Stage.main37Full_F125 point).1,
    fun _ point ↦ (BeyondImp037Stage.main37Full_F125 point).2.1,
    fun _ point ↦ machineRuntime_measurable _ _ point,
    fun _ point ↦ measurableSet_returns _ _ point,
    fun _ point ↦ (BeyondImp037Stage.main37Full_F125 point).2.2,
    BeyondImp037Stage.main37Full_expected_finite,
    main37Full_expected_uniform17_9⟩

public theorem lasVegas17_statement_correspondence :
    let S : ℝ → Prop := fun a ↦
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ (a + ε)))
    (S ((17 : ℝ) / 9) ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤
            ENNReal.ofReal (C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)))) ∧
    (S ((19 : ℝ) / 10) ↔ UDG.Improvement.ExactDiameterLasVegas19_10) ∧
    (S ((23 : ℝ) / 12) ↔ UDG.Improvement.ExactDiameterLasVegas23_12) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

public theorem lasVegas17_9_implies_19_10
    (h : ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((17 : ℝ) / 9 + ε)))) :
    UDG.Improvement.ExactDiameterLasVegas19_10 := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨code, K, hK, f1, f2, f3, f4, f5, f6, ?_⟩
  unfold UDG.Improvement.UniformExpectedBound19_10
  intro ε hε
  obtain ⟨C, hC, N, hN⟩ := f7 ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1
    (by linarith [show (17 : ℝ) / 9 < 19 / 10 by norm_num])

public theorem exactDiameterLasVegas19_10_of_17_9 :
    UDG.Improvement.ExactDiameterLasVegas19_10 :=
  lasVegas17_9_implies_19_10 exactDiameterLasVegas17_9

public theorem exactDiameterLasVegas23_12_of_17_9 :
    UDG.Improvement.ExactDiameterLasVegas23_12 :=
  UDG.Improvement.improved19_implies_improved23 exactDiameterLasVegas19_10_of_17_9

public theorem exactDiameterLasVegas27_14_of_17_9 :
    UDG.Improvement.ExactDiameterLasVegas27_14 :=
  UDG.Improvement.improved23_implies_improved27 exactDiameterLasVegas23_12_of_17_9

public theorem exactDiameterLasVegas29_15_of_17_9 :
    UDG.Improvement.ExactDiameterLasVegas29_15 :=
  UDG.Improvement.improved27_implies_improved29 exactDiameterLasVegas27_14_of_17_9

public theorem exactDiameterLasVegas31_16_of_17_9 :
    UDG.Improvement.ExactDiameterLasVegas31_16 :=
  UDG.Improvement.improved29_implies_improved31 exactDiameterLasVegas29_15_of_17_9

public theorem exactDiameterLasVegas_of_17_9 : UDG.Spec.ExactDiameterLasVegas :=
  UDG.Improvement.improved_implies_baseline exactDiameterLasVegas31_16_of_17_9

end BeyondImp037Thm

#print axioms BeyondImp037Stage.main36Full_eq_skeleton37
#print axioms BeyondImp037Stage.main37Full_eq_skeleton37
#print axioms BeyondImp037Stage.stageSkeleton36_eq_37
#print axioms BeyondImp037Stage.round36_round37_driver_eq
#print axioms BeyondImp037Stage.rounds37_chargedAt
#print axioms BeyondImp037Stage.cont37Cost_nonneg
#print axioms BeyondImp037Stage.mn37_join
#print axioms BeyondImp037Stage.mn37_rest_free
#print axioms BeyondImp037Stage.mn37_stage
#print axioms BeyondImp037Stage.mn37_count_eq
#print axioms BeyondImp037Stage.mn37_mainPath
#print axioms BeyondImp037Stage.mn37_sum_split
#print axioms BeyondImp037Stage.mn37_mainPath_split
#print axioms BeyondImp037Stage.main37Full_cases
#print axioms BeyondImp037Stage.main37Full_cases_concrete
#print axioms BeyondImp037Stage.main37Full_F125
#print axioms BeyondImp037Stage.main37Full_expected_finite
#print axioms BeyondImp037Stage.mn37_ledger_le
#print axioms BeyondImp037Stage.mn37_ledger_nonneg
#print axioms BeyondImp037Stage.main37Full_cases_ledger
#print axioms BeyondImp037Thm.final37_program_eq
#print axioms BeyondImp037Thm.prefixSteps37_eq_shape
#print axioms BeyondImp037Thm.pr37SmallSteps_le
#print axioms BeyondImp037Thm.main37Full_expected_uniform17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas17_9
#print axioms BeyondImp037Thm.lasVegas17_statement_correspondence
#print axioms BeyondImp037Thm.lasVegas17_9_implies_19_10
#print axioms BeyondImp037Thm.exactDiameterLasVegas19_10_of_17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas23_12_of_17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas27_14_of_17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas29_15_of_17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas31_16_of_17_9
#print axioms BeyondImp037Thm.exactDiameterLasVegas_of_17_9
