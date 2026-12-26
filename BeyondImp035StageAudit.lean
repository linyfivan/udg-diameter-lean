module

public import BeyondImp035PrefixAudit
public import BeyondImp035DriverAudit
public import BeyondImp035PieceAudit
public import BeyondImp035ReadoutAudit
public import BeyondImp035LedgerAudit
public import BeyondImp034StageAudit
public import Imp13MainAudit

set_option autoImplicit false

namespace BeyondImp035Stage

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp035Spec BeyondImp035Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035Readout BeyondImp035Small
  BeyondImp035Ledger BeyondImp034Stage
open scoped ENNReal

@[expose] public def cont35Rest : Stmt :=
  .seq fillPos31 (.seq rounds35 main74Ret)

@[expose] public def cont35 : Stmt :=
  .seq draws34Prologue (.seq (smpPreDrawProgram 128) cont35Rest)

@[expose] public def main35Full : Stmt := main35 cont35

@[expose] public def stageSkeleton35 (deltaProg smallBody drvFlag : Stmt) : Stmt :=
  .seq
    (.seq (setup74Program 128 128)
      (.seq (pr31Patch 128)
        (.seq (setup31Extra 128)
          (.seq (.seq deltaProg (.seq (setup74Bits 128) (smallFlag74Program 128)))
            (iteCell dir74N main74Zero
              (.seq (geomKeys74 128)
                (iteCell dir74Disc
                  (.seq (geomDictProg74 128)
                    (iteCell dir74Small
                      (.seq produce74 (.seq (copyWordCell dir74E dir74Ans)
                        (.seq (.seq small74Setup (whileCell 176 smallBody)) sampler74Prologue)))
                      (allPairs74 bfs74)))
                  .retInf)))))))
    (.seq (bernFamilyProgram low74Sampler)
      (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
        (.seq fillPos31
          (.seq (rounds31Of
            (.seq (BeyondImp033Views.round33Views bfs74)
              (.seq rdInit
                (.seq (whileCell 179
                  (.seq drvFlag (.seq (iteCell 150 skipStmt (dr31Large BeyondImp033Piece.piece33))
                    (.seq (addConstCell 178 178 1) (subConstCell 179 179 1)))))
                  dr31Handoff))))
            main74Ret)))))

public theorem main34Full_eq_skeleton :
    main34Full = stageSkeleton35 (BeyondImp034Param.p34DeltaProgram 128) smBody rdFlag := rfl

public theorem main35Full_eq_skeleton :
    main35Full = stageSkeleton35 (p35DeltaProgram 128) smBody35 BeyondImp035Flags.rdFlag35 := rfl

section Costs
variable {n : ℕ}

@[expose] public noncomputable def loop35Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℕ :=
  ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round35Charge K cg ctx L t u j else 0)

@[expose] public noncomputable def cont35Cost (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℝ :=
  (loop35Charge K cg ctx L t u : ℝ) + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ)

public theorem cont35Cost_nonneg (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) : 0 ≤ cont35Cost K cg ctx L t u := by
  unfold cont35Cost; positivity

end Costs

public theorem mn35_join {n w : ℕ} (point : Input n) (L : StaticData74 n) {m : Mem w}
    (st : Static74 m (main35Ctx point L) L) :
    UDG.Spec.exactDiameter point =
        ((answerAfter35 (main35Ctx point L) L
          (max (main35Ctx point L).E
            (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
          (main35Ctx point L).activeRounds : ℕ) : ℕ∞) ∧
      answerAfter35 (main35Ctx point L) L
          (max (main35Ctx point L).E
            (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
          (main35Ctx point L).activeRounds =
        max (main35Ctx point L).E
          (max (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ)
            (largeEccMax35 (main35Ctx point L) L)) := by
  have val := exactDiameter_eq_answerAfter35 point (L.E (UDG.Spec.unitDiskGraph point))
    (p35Delta n) st
  obtain ⟨hc, -, hclose⟩ := st.small_hyps
  have he := ediam_eq35 (main35Ctx point L) L hc hclose
  rw [← st.E_eq] at he
  refine ⟨val, ?_⟩
  have e := (ediam_eq_answerAfter35 st).symm.trans he
  exact_mod_cast e

section Cont
variable {n : ℕ}

public theorem mn35_rest_free {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds35LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds35 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) (L : StaticData74 n) (hn : 0 < n) (hΔ : (main35Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main35Ctx point L).rounds * ((2 * (main35Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main35Ctx point L) L t
      (max (main35Ctx point L).E (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
      σ1.memory) (z : Fin n) :
    Stg31ContFree cont35Rest σ1 128 (lay31Draws n) 1 ((main35Ctx point L).Δ ^ 2) n z
      (UDG.Spec.exactDiameter point)
      (fun U ↦ cont35Cost (Kof n) cg (main35Ctx point L) L t (draws33Of U)) := by
  intro l out hlen inv
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (main35Ctx point L) (by have := delta_le_of_sq_le hΔ; omega)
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
  have D1 := drawsAt34_of_smpArray (main35Ctx point L) cap inv.arr hlen z

  obtain ⟨k1, s1, e1, clean, F2, hk1⟩ :=
    fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1 (fun _ ↦ false) 0 out rfl
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2

  obtain ⟨val, join⟩ := mn35_join point L st
  obtain ⟨h0, h1'⟩ := main35_ans_le st
  have h1 : answerAfter35 (main35Ctx point L) L
      (max (main35Ctx point L).E
        (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
      (main35Ctx point L).activeRounds ≤ n := join ▸ h1'
  have nl := lay31_n_lt n
  have RS : RoundState35 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main35Ctx point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main35Ctx point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (main35Ctx point L).E (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
      s1.memory :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩
  obtain ⟨k2, s2, e2, cell, -, -, hk2⟩ := hspec bfs74_seeds hT bfsReady74_ansFrame
    (main35Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ s1.memory hn rfl (by omega) hΔ RS
    (fun _ ↦ false) 0 s1 rfl
  refine ⟨k1 + (k2 + (2 + 1)), ?_, fun suffix ↦ ?_⟩
  · unfold cont35Cost loop35Charge
    have hk : k1 + (k2 + (2 + 1)) ≤ (∑ j : Fin (main35Ctx point L).rounds,
        (if (j : ℕ) < (main35Ctx point L).activeRounds then round35Charge (Kof n) cg
          (main35Ctx point L) L t (draws33Of (smpReadTable out.memory (lay33Draws n) 1
            ((main35Ctx point L).Δ ^ 2) z)) j else 0)) +
        (cg * ((main35Ctx point L).activeRounds + 1) + (23 * n + 24)) := by omega
    have hk' := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hk' ⊢
    exact hk'
  · rw [val]
    unfold cont35Rest
    exact Exec.seqNormal (e1.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (Exec.seqNormal (e2.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
        (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 nl)))

public theorem mn35_stage {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds35LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds35 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main35At point σ0 L) (z : Fin n)
    (t : Fin (table74Len (main35Ctx point L)) → Bool) (tape : BitTape) (k : ℕ)
    (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ σ1 : Store (wordWidth 96 n),
      (∀ tape', Exec tape' draws34Prologue final 0 16 (.normal σ1 0)) ∧
      Stg31DrawReady σ1 128 n (lay31D n) (lay31Draws n) (1 * (main35Ctx point L).Δ ^ 2) ∧
      Stg31ContFree cont35Rest σ1 128 (lay31Draws n) 1 ((main35Ctx point L).Δ ^ 2) n z
        (UDG.Spec.exactDiameter point)
        (fun U ↦ cont35Cost (Kof n) cg (main35Ctx point L) L t (draws33Of U)) := by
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
  have base : Base31 (main35Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  obtain ⟨k', σ1, e, hk, hm⟩ := draws34Prologue_spec (K := (main35Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3 tape 0 final rfl
  subst hk
  have F : FrameOn (mn31W n) final.memory σ1.memory := by
    rw [hm]; exact draws34Mem_frame _ _
  have base1 := mn31_base_frame base F fun a h ↦ h
  refine ⟨σ1, fun tape' ↦ e.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), ?_,
    mn35_rest_free hspec hT point L pos le t base1 z⟩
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

public theorem mn35_count_eq {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main35At point σ0 L) :
    1 * (main35Ctx point L).Δ ^ 2 = p35Rho n ∧ Holds σ0.memory dir74Rho (p35Rho n) := by
  obtain ⟨h, e⟩ := M.rho_cell
  exact ⟨by rw [one_mul, e], h⟩

public theorem mn35_mainPath {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds35LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds35 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main35At point σ0 L) :
    (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤
        (k0 : ℝ≥0∞) + (33 * (table74Len (main35Ctx point L) : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) ((main35Ctx point L).Δ ^ 2) +
            ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
              (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) *
                ENNReal.ofReal (uavg (fun u : Draws33 (main35Ctx point L) ↦
                  cont35Cost (Kof n) cg (main35Ctx point L) L t u))) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main35Ctx point L) pos le
  obtain ⟨F1, F2, F5, -, ex⟩ := stg31_mainPath init σ0 main35Prefix main35Full
    cont35 draws34Prologue cont35Rest k0 0 16 prefixRun pos le fits apart room M.bern
    (compose_seq_prefix_bernFamily prefixRun) (Cs := 128) (R := 1)
    (S := (main35Ctx point L).Δ ^ 2) pos hbw hMb hq hfit (stg31_composeNext_seq _ _ _)
    (UDG.Spec.exactDiameter point) ⟨0, pos⟩
    (fun t U ↦ cont35Cost (Kof n) cg (main35Ctx point L) L t (draws33Of U))
    (fun t U ↦ cont35Cost_nonneg _ _ _ _ _ _)
    (fun t tape k final cursor run table ↦
      mn35_stage hspec hT point M ⟨0, pos⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  have e : ∀ t : Fin (table74Len (main35Ctx point L)) → Bool,
      uavg (fun U : Fin 1 → Fin ((main35Ctx point L).Δ ^ 2) → Fin n ↦
        cont35Cost (Kof n) cg (main35Ctx point L) L t (draws33Of U)) =
      uavg (fun u : Draws33 (main35Ctx point L) ↦
        cont35Cost (Kof n) cg (main35Ctx point L) L t u) :=
    fun t ↦ uavg_draws33Of (fun u ↦ cont35Cost (Kof n) cg (main35Ctx point L) L t u)
  simp only [e, one_mul, Nat.cast_zero, add_zero] at ex
  exact ex

end Cont

section Split

public theorem mn35_sum_split {n : ℕ} (hn : 0 < n) (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℕ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont35Cost K cg ctx L t u)) =
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop35Charge K cg ctx L t u : ℕ) : ℝ))) +
      ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have e : ∀ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont35Cost K cg ctx L t u)) =
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop35Charge K cg ctx L t u : ℕ) : ℝ))) +
          ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
    intro t
    have h0 : 0 ≤ uavg (fun u : Draws33 ctx ↦ ((loop35Charge K cg ctx L t u : ℕ) : ℝ)) := by
      have := uavg_mono (f := fun _ : Draws33 ctx ↦ (0 : ℝ))
        (g := fun u : Draws33 ctx ↦ ((loop35Charge K cg ctx L t u : ℕ) : ℝ))
        (fun _ ↦ Nat.cast_nonneg _)
      rwa [uavg_const] at this
    unfold cont35Cost
    rw [uavg_add, uavg_const, ENNReal.ofReal_add h0 (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn35_mainPath_split {n : ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds35LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds35 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main35At point σ0 L) :
    (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main35Ctx point L) + 1) + 16 +
            draw33Nat n ((main35Ctx point L).Δ ^ 2) +
            (cg * ((main35Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
            (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main35Ctx point L) ↦
                ((loop35Charge (Kof n) cg (main35Ctx point L) L t u : ℕ) : ℝ))) := by
  obtain ⟨F1, F2, F5, ex⟩ := mn35_mainPath hspec hT point init prefixRun M
  obtain ⟨pos, -⟩ := M.sampler
  refine ⟨F1, F2, F5, ex.trans ?_⟩
  set ctx := main35Ctx point L with hctx
  have split := mn35_sum_split pos (Kof n) cg ctx L (ctx.Δ ^ 2)
  have hdraw := mn34_drawCost_le pos (ctx.Δ ^ 2)
  set Sl := ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
    (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((loop35Charge (Kof n) cg ctx L t u : ℕ) : ℝ)))
    with hSl
  have split' : ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont35Cost (Kof n) cg ctx L t u)) =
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

public theorem main35Full_cases {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds35LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds35 cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    {n : ℕ} (point : Input n) :
    (Early35 point ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main35At point σ0 L ∧ k0 ≤ prefixSteps35 n ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main35Ctx point L) + 1) + 16 +
            draw33Nat n ((main35Ctx point L).Δ ^ 2) +
            (cg * ((main35Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
            (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main35Ctx point L) ↦
                ((loop35Charge (Kof n) cg (main35Ctx point L) L t u : ℕ) : ℝ)))) := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main35_cases cont35 point init with h | ⟨ne, k0, σ0, L, run, M, hk0⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, mn35_mainPath_split hspec hT point init run M⟩

public theorem main35Full_cases_concrete (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cg : ℕ, cgDrv35 ≤ cg → ∀ {n : ℕ} (point : Input n),
    (Early35 point ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main35At point σ0 L ∧ k0 ≤ prefixSteps35 n ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main35Ctx point L) + 1) + 16 +
            draw33Nat n ((main35Ctx point L).Δ ^ 2) +
            (cg * ((main35Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
            (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main35Ctx point L) ↦
                ((loop35Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) cg
                  (main35Ctx point L) L t u : ℕ) : ℝ)))) := by
  obtain ⟨C, C1, hC, hC1, h⟩ :=
    rounds35_constants ε hε BeyondImp035Piece.round35Piece_constants
  exact ⟨C, C1, hC, hC1, fun cg hcg n point ↦
    main35Full_cases (h cg hcg).2 (BeyondImp033Driver.queryConsts74_T _ C C1 ε) point⟩

public theorem main35Full_F125 {n : ℕ} (point : Input n) :
    (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
      .returned result time → result = UDG.Spec.exactDiameter point) ∧
    (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) := by
  obtain ⟨C, C1, -, -, h⟩ := main35Full_cases_concrete 1 one_pos
  rcases h cgDrv35 le_rfl point with ⟨-, F1, F2, F5, -⟩ | ⟨-, -, -, -, -, -, F1, F2, F5, -⟩
  · exact ⟨F1, F2, F5⟩
  · exact ⟨F1, F2, F5⟩

public theorem main35Full_expected_finite (n : ℕ) (point : Input n) :
    expectedSteps main35Full.toProgram 96 n point < ⊤ := by
  obtain ⟨C, C1, -, -, h⟩ := main35Full_cases_concrete 1 one_pos
  rcases h cgDrv35 le_rfl point with ⟨-, -, -, -, ex⟩ | ⟨-, k0, σ0, L, -, -, -, -, -, ex⟩
  · exact lt_of_le_of_lt ex (ENNReal.natCast_lt_top _)
  · refine lt_of_le_of_lt ex (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ?_⟩)
    refine ENNReal.sum_lt_top.mpr fun t _ ↦ ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt ((Finset.single_le_sum
      (f := fun t : Fin (table74Len (main35Ctx point L)) → Bool ↦
        ∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j))
      (fun _ _ ↦ zero_le) (mem_univ t)).trans
        (stg31_bernMass_eq_one n _ _).le) ENNReal.one_lt_top

end Final

section Ledger

public theorem mn35_ledger_le {n : ℕ} (K : RoundConsts74) (cg : ℕ) {point : Input n}
    {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n} (M : Main35At point σ0 L) :
    ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
        (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) *
          ENNReal.ofReal (uavg (fun u : Draws33 (main35Ctx point L) ↦
            ((loop35Charge K cg (main35Ctx point L) L t u : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ledgerBound35 K cg (main35Ctx point L) L
        (((main35Ctx point L).Δ : ℝ) ^ 2)) := by
  obtain ⟨pos, hρ, -⟩ := M.sampler
  have hΔ : 1 ≤ (main35Ctx point L).Δ := by
    have h25 : 25 ≤ p35Delta n := p35t_main_delta_ge M.main
    exact le_trans (by norm_num) h25
  exact ld35_ledger_le_rho K cg (main35Ctx point L) L pos hΔ M.boundary hρ

public theorem main35Full_cases_ledger (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cg : ℕ, cgDrv35 ≤ cg → ∀ {n : ℕ} (point : Input n),
    (Early35 point ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main35At point σ0 L ∧ k0 ≤ prefixSteps35 n ∧
      (∀ tape steps, observe main35Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main35Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main35Full.toProgram 96 point tape) ∧
      expectedSteps main35Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main35Ctx point L) + 1) + 16 +
            draw33Nat n ((main35Ctx point L).Δ ^ 2) +
            (cg * ((main35Ctx point L).activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (ledgerBound35 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) cg
            (main35Ctx point L) L (((main35Ctx point L).Δ : ℝ) ^ 2))) := by
  obtain ⟨C, C1, hC, hC1, h⟩ := main35Full_cases_concrete ε hε
  refine ⟨C, C1, hC, hC1, fun cg hcg n point ↦ ?_⟩
  rcases h cg hcg point with h | ⟨ne, k0, σ0, L, M, hk0, F1, F2, F5, ex⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, F1, F2, F5,
      ex.trans (add_le_add le_rfl (mn35_ledger_le _ cg M))⟩

end Ledger

end BeyondImp035Stage

#print axioms BeyondImp035Stage.main34Full_eq_skeleton
#print axioms BeyondImp035Stage.main35Full_eq_skeleton
#print axioms BeyondImp035Stage.cont35Cost_nonneg
#print axioms BeyondImp035Stage.mn35_join
#print axioms BeyondImp035Stage.mn35_rest_free
#print axioms BeyondImp035Stage.mn35_stage
#print axioms BeyondImp035Stage.mn35_count_eq
#print axioms BeyondImp035Stage.mn35_mainPath
#print axioms BeyondImp035Stage.mn35_sum_split
#print axioms BeyondImp035Stage.mn35_mainPath_split
#print axioms BeyondImp035Stage.main35Full_cases
#print axioms BeyondImp035Stage.main35Full_cases_concrete
#print axioms BeyondImp035Stage.main35Full_F125
#print axioms BeyondImp035Stage.main35Full_expected_finite
#print axioms BeyondImp035Stage.mn35_ledger_le
#print axioms BeyondImp035Stage.main35Full_cases_ledger
