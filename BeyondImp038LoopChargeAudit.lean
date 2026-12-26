module

public import BeyondImp038StageAudit
public import BeyondImp038IdleAudit
public import BeyondImp038RestChargeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038LoopCharge

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp033Layout BeyondImp033Route BeyondImp033Spec BeyondImp033Views BeyondImp033Classify
  BeyondImp035Param BeyondImp035Prefix BeyondImp035Spec BeyondImp035Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035Readout BeyondImp035Small
  BeyondImp035Driver31 BeyondImp034Stage BeyondImp036Param BeyondImp036Driver BeyondImp036Wrap
  BeyondImp036Piece BeyondImp036Partition BeyondImp036Type BeyondImp036Acc BeyondImp036TwoBatch
  BeyondImp033Stitch
  BeyondImp037Param BeyondImp037Prefix BeyondImp037Driver BeyondImp037Wrap BeyondImp037Ledger
  BeyondImp037Total BeyondImp037Small BeyondImp037ConvCharge BeyondImp037Stage BeyondImp037Views
  BeyondImp037Call BeyondImp037Piece BeyondImp037SmPiece
  BeyondImp038Param BeyondImp038Arena BeyondImp038DenseCallSpec BeyondImp038Type
  BeyondImp038Piece BeyondImp038NsInit BeyondImp038Driver BeyondImp038DenseCand BeyondImp038NsLayout
  BeyondImp038Stage BeyondImp038Idle BeyondImp038RestCharge BeyondImp038CostSum
  BeyondImp038RetainedRuns
open scoped ENNReal

@[expose] public def idleX38 : FamPost38 := fun ctx L F₀ F _ ↦ IdleOff38 ctx L F₀ F

public theorem rounds38_specIdle {cgP cgL : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cgL)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds38LoopSpecWith truePre38 idleX38 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds38
      cgV33 cgP cgL := by
  intro hbfs hR n ctx L raw u j0 ans0 F₀ m h32 hj hans hΔ rs ok h0 _
  refine MemSpec.mono (rounds38I_spec hcg h16 rep Cpos C1pos lin hbfs hR ctx L raw u j0 ans0 F₀ m
    h32 hj hans hΔ rs ok h0) ?_
  rintro k m' ⟨a, s, f, Ds, F, hDs, ok', idle, c', hk⟩
  exact ⟨a, s, f, Ds, F, hDs, ok', c', idle, hk⟩

section Cost

variable {n : ℕ}

@[expose] public noncomputable def chR38 (C C1 ε : ℝ) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) : ℕ :=
  roundDet37 (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000)
      (2 * cgP + 403318) 2 ctx L j +
    5 * round37Coef (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000)
      (2 * cgP + 403318) 2 n * retainedRuns38 ctx L j u +
    denseRound38 ctx L u j (selected35 ctx L)

@[expose] public noncomputable def loopCost38 (C C1 ε : ℝ) (cgP cgL : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) : ℕ :=
  nsInitCost38 n L ctx.Δ +
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then chR38 C C1 ε cgP ctx L u j else 0) +
    cgL * (ctx.activeRounds + 1) +
    BeyondImp038DenseCallSpec.potCoef38 62640 1 n * BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ

public theorem round38_le_chR38 {cgP : ℕ} (hcP : 200 ≤ cgP) {C C1 ε : ℝ}
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (L : StaticData74 n)
    (hv : L.Valid ctx.point ctx.Δ) (hΔ1 : 1 ≤ ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L,
      Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (D p)) :
    round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j D ≤ chR38 C C1 ε cgP ctx L u j := by
  have hΔ2 : 1 ≤ ctx.Δ ^ 2 := Nat.one_le_pow _ _ hΔ1
  have e1 := queryConsts74_Qg_T (bfsSteps74 bs74CB) (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000
  have e2 := queryConsts74_Ag_T (bfsSteps74 bs74CB) (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000
  have hG : (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000).Qg +
      (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000).Ag ≤
      (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000).Qg +
        (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000).Ag +
        (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000).cU := by
    rw [e1, e2]
    exact Nat.le_add_right _ _
  have hgeo : geoFix35 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L ≤
      geoFix35 (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000) ctx L :=
    le_of_eq (geoFix35_queryConsts74_T _ _ C C1 ε n 1000 ctx L)
  have hcV : cgV33 + 175 ≤ 2 * cgP + 403318 := by unfold cgV33; omega
  have hcg : 2 * cgP + 76100 ≤ 2 * cgP + 403318 := by omega
  have hrec := round38MachineCost_reconcile cgV33 cgP (bfsSteps74 bs74CB) ctx L hv u j D
  have hrest := rest38_le_det (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
    (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε n 1000)
    (cgV := cgV33) (cgP := cgP) (cg := 2 * cgP + 403318) (c := 2)
    hG hcg hcV hcP le_rfl ctx hσ L hv
    hgeo (ordCost33_bfs_double bs74CB n (ctx.Δ ^ 2) hΔ2) u j D hD
  unfold chR38
  omega

end Cost

public abbrev CtxPred38 : Type := ∀ {n : ℕ}, Section74Context n → StaticData74 n → Prop

@[expose] public def good38 : CtxPred38 := fun {n} ctx _ ↦ ctx.Δ = p38Delta n

public theorem good38_main {n : ℕ} (point : Input n) (L : StaticData74 n) :
    good38 (main38Ctx point L) L := rfl

@[expose] public def Loop38ChargeOn (Good : CtxPred38) (X : FamPost38)
    (Kof : ℕ → RoundConsts74) (cgV cgP cg : ℕ) (cost : LoopCost38) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38)
    (m : Mem (wordWidth 96 n)),
    Good ctx L → 32 ≤ n → ctx.Δ ^ 2 ≤ n → Static74 m ctx L →
    (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
      Piece38Ok (Kof n) ctx L u j p (Ds j p)) →
    CacheFamilyOK38 ctx L F m → (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) →
    X ctx L CacheFamily38.init F m →
    nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round38MachineCost cgV cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
      cg * (ctx.activeRounds + 1) + potR38 L ctx.σ F ≤ cost ctx L u

@[expose] public def Loop38ChargedOn (Good : CtxPred38) (cost : LoopCost38) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    Good ctx L → 32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
    MemSpec nsRounds38 m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      k ≤ cost ctx L u

public theorem Loop38ChargedAt.on {cost : LoopCost38} (h : Loop38ChargedAt cost)
    (Good : CtxPred38) : Loop38ChargedOn Good cost :=
  fun ctx L raw u j0 ans0 m _ ↦ h ctx L raw u j0 ans0 m

public theorem loop38ChargedOn_of {Good : CtxPred38} {Pre : FamPre38} {X : FamPost38}
    {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ} {cost : LoopCost38}
    (hspec : Rounds38LoopSpecWith Pre X (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds38 cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m : Mem (wordWidth 96 n)),
      Static74 m ctx L → CacheFamilyOK38 ctx L CacheFamily38.init m →
        Pre ctx L CacheFamily38.init m)
    (hch : Loop38ChargeOn Good X Kof cgV cgP cg cost) : Loop38ChargedOn Good cost := by
  intro n ctx L raw u j0 ans0 m hg hn hj hans hΔ rs
  refine MemSpec.mono (nsRounds38_with hspec hPre ctx L raw u j0 ans0 m hn hj hans hΔ rs) ?_
  rintro k m' ⟨a, st, f, Ds, F, hDs, ok, calls, x, hk⟩
  exact ⟨a, st, f, hk.trans (hch ctx L u Ds F m' hg hn hΔ st hDs ok calls x)⟩

public theorem loop38ChargeOn_idle {cgP cgL : ℕ} (hcP : 200 ≤ cgP) {C C1 ε : ℝ} :
    Loop38ChargeOn good38 idleX38 (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
      cgV33 cgP cgL (loopCost38 C C1 ε cgP cgL) := by
  intro n ctx L u Ds F m hg h32 hΔ st hDs ok calls idle
  have hv : L.Valid ctx.point ctx.Δ := st.valid
  have hσ : ctx.σ = 36 := (congrArg Section74Context.σ st.paper).trans rfl
  have hg' : ctx.Δ = p38Delta n := hg
  have hΔ1 : 1 ≤ ctx.Δ := by rw [hg']; exact p38Delta_pos (by omega)
  have hn8 : n ≤ ctx.Δ ^ 8 := by rw [hg']; exact le_p38Delta_pow n
  have hp := potR38_final_le hv hΔ1 hn8 ok idle
  have hS : ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) ≤
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        chR38 C C1 ε cgP ctx L u j else 0) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact round38_le_chR38 hcP ctx (by omega) L hv hΔ1 u j (Ds j) (hDs j hj)
    · exact le_rfl
  change _ ≤ loopCost38 C C1 ε cgP cgL ctx L u
  unfold loopCost38
  omega

public theorem loop38ChargedOn_concrete {cgP cgL : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cgL)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Loop38ChargedOn good38 (loopCost38 C C1 ε cgP cgL) :=
  loop38ChargedOn_of (rounds38_specIdle hcg h16 rep Cpos C1pos lin) truePre38_init
    (loop38ChargeOn_idle (by omega))

section Chain

variable {n : ℕ}

public theorem mn38_rest_freeOn {Good : CtxPred38} {cost : LoopCost38}
    (hspec : Loop38ChargedOn Good cost)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main38Ctx point L).Δ ^ 2 ≤ n)
    (hG : Good (main38Ctx point L) L)
    (t : Fin ((main38Ctx point L).rounds * ((2 * (main38Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main38Ctx point L) L t
      (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      σ1.memory) (z : Fin n) :
    Stg31ContFree cont38Rest σ1 128 (lay31Draws n) 1 ((main38Ctx point L).Δ ^ 2) n z
      (UDG.Spec.exactDiameter point)
      (fun U ↦ cont38Cost cost (main38Ctx point L) L (draws33Of U)) := by
  intro l out hlen inv
  obtain ⟨k1, k2, hk1, ⟨m2, hk2⟩, ex⟩ :=
    mn38_rest_core (P := fun k _ ↦ k ≤ cost (main38Ctx point L) L
        (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main38Ctx point L).Δ ^ 2) z)))
      point L h32 hΔ t base z l out hlen inv fun m1 RS ↦
        (hspec (main38Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ m1 hG h32 rfl
          (by have := word_big n; have := lay31_n_lt n; have := (main35_ans_le RS.static).1; omega)
          hΔ RS).mono
          fun k m' ⟨a, _, _, hk⟩ ↦ ⟨a, hk⟩
  refine ⟨k1 + (k2 + (2 + 1)), ?_, ex⟩
  unfold cont38Cost
  have hk : k1 + (k2 + (2 + 1)) ≤ cost (main38Ctx point L) L
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main38Ctx point L).Δ ^ 2) z)) +
      (23 * n + 24) := by omega
  have hk' := (Nat.cast_le (α := ℝ)).mpr hk
  push_cast at hk' ⊢
  exact hk'

public theorem mn38_stageOn {Good : CtxPred38} {cost : LoopCost38}
    (hspec : Loop38ChargedOn Good cost)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (hG : Good (main38Ctx point L) L)
    (M : Main38At point σ0 L) (z : Fin n)
    (t : Fin (table74Len (main38Ctx point L)) → Bool) (tape : BitTape) (k : ℕ)
    (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ σ1 : Store (wordWidth 96 n),
      (∀ tape', Exec tape' draws34Prologue final 0 16 (.normal σ1 0)) ∧
      Stg31DrawReady σ1 128 n (lay31D n) (lay31Draws n) (1 * (main38Ctx point L).Δ ^ 2) ∧
      Stg31ContFree cont38Rest σ1 128 (lay31Draws n) 1 ((main38Ctx point L).Δ ^ 2) n z
        (UDG.Spec.exactDiameter point)
        (fun U ↦ cont38Cost cost (main38Ctx point L) L (draws33Of U)) := by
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
  have base : Base31 (main38Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  obtain ⟨k', σ1, e, hk, hm⟩ := draws34Prologue_spec (K := (main38Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3 tape 0 final rfl
  subst hk
  have F : FrameOn (mn31W n) final.memory σ1.memory := by
    rw [hm]; exact draws34Mem_frame _ _
  have base1 := mn31_base_frame base F fun a h ↦ h
  refine ⟨σ1, fun tape' ↦ e.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), ?_,
    mn38_rest_freeOn hspec point L h32 le hG t base1 z⟩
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

public theorem mn38_mainPathOn {Good : CtxPred38} {cost : LoopCost38}
    (hspec : Loop38ChargedOn Good cost)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (hG : Good (main38Ctx point L) L)
    (prefixRun : ∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main38At point σ0 L) :
    (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤
        (k0 : ℝ≥0∞) + (33 * (table74Len (main38Ctx point L) : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) ((main38Ctx point L).Δ ^ 2) +
            ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
              (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
                ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
                  cont38Cost cost (main38Ctx point L) L u))) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main38Ctx point L) pos le
  obtain ⟨F1, F2, F5, -, ex⟩ := stg31_mainPath init σ0 main38Prefix main38Full
    cont38 draws34Prologue cont38Rest k0 0 16 prefixRun pos le fits apart room M.bern
    (compose_seq_prefix_bernFamily prefixRun) (Cs := 128) (R := 1)
    (S := (main38Ctx point L).Δ ^ 2) pos hbw hMb hq hfit (stg31_composeNext_seq _ _ _)
    (UDG.Spec.exactDiameter point) ⟨0, pos⟩
    (fun _ U ↦ cont38Cost cost (main38Ctx point L) L (draws33Of U))
    (fun _ U ↦ cont38Cost_nonneg _ _ _ _)
    (fun t tape k final cursor run table ↦
      mn38_stageOn hspec point hG M ⟨0, pos⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  have e : uavg (fun U : Fin 1 → Fin ((main38Ctx point L).Δ ^ 2) → Fin n ↦
        cont38Cost cost (main38Ctx point L) L (draws33Of U)) =
      uavg (fun u : Draws33 (main38Ctx point L) ↦ cont38Cost cost (main38Ctx point L) L u) :=
    uavg_draws33Of (fun u ↦ cont38Cost cost (main38Ctx point L) L u)
  simp only [e, one_mul, Nat.cast_zero, add_zero] at ex
  exact ex

public theorem mn38_mainPath_splitOn {Good : CtxPred38} {cost : LoopCost38}
    (hspec : Loop38ChargedOn Good cost)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (hG : Good (main38Ctx point L) L)
    (prefixRun : ∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main38At point σ0 L) :
    (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
            (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
                ((cost (main38Ctx point L) L u : ℕ) : ℝ))) := by
  obtain ⟨F1, F2, F5, ex⟩ := mn38_mainPathOn hspec point init hG prefixRun M
  obtain ⟨pos, -⟩ := M.sampler
  refine ⟨F1, F2, F5, ex.trans ?_⟩
  have split := mn38_sum_split pos cost (main38Ctx point L) L ((main38Ctx point L).Δ ^ 2)
  have hdraw := mn34_drawCost_le pos ((main38Ctx point L).Δ ^ 2)
  have split' : ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
      (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
      ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
        cont38Cost cost (main38Ctx point L) L u)) =
      ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
        (∏ k, bernProb n ((main38Ctx point L).Δ ^ 2) (t k)) *
          ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
            ((cost (main38Ctx point L) L u : ℕ) : ℝ))) + ((23 * n + 24 : ℕ) : ℝ≥0∞) := split
  rw [split']
  generalize ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
        (∏ k, bernProb n ((main38Ctx point L).Δ ^ 2) (t k)) *
          ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
            ((cost (main38Ctx point L) L u : ℕ) : ℝ))) = Sl
  calc (k0 : ℝ≥0∞) + (33 * (table74Len (main38Ctx point L) : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost n (lay31D n) ((main38Ctx point L).Δ ^ 2) +
          (Sl + ((23 * n + 24 : ℕ) : ℝ≥0∞)))
      ≤ (k0 : ℝ≥0∞) + (33 * (table74Len (main38Ctx point L) : ℝ≥0∞) + 1) +
        (((16 : ℕ) : ℝ≥0∞) + (draw33Nat n ((main38Ctx point L).Δ ^ 2) : ℝ≥0∞) +
          (Sl + ((23 * n + 24 : ℕ) : ℝ≥0∞))) := by
        gcongr
    _ = ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
          draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) + Sl := by
        push_cast; ring

public theorem mn38_mainPath_concrete' {cgP cgL : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cgL)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main38At point σ0 L) :
    (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
            (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
              ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
                ((loopCost38 C C1 ε cgP cgL (main38Ctx point L) L u : ℕ) : ℝ))) :=
  mn38_mainPath_splitOn (loop38ChargedOn_concrete hcg h16 rep Cpos C1pos lin) point init
    (good38_main point L) prefixRun M

end Chain

section Expect

public theorem loopCost38_expected_asymptotic {ε : ℝ} (hε : 0 < ε) (cgP cgL : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p38Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ →
      uavg (fun u : Draws33 ctx ↦ ((loopCost38 C C1 ε' cgP cgL ctx L u : ℕ) : ℝ)) ≤
        Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨Cd, hCd, hd⟩ := as38_dense_expected_asymptotic hε (2 * bs74CB + 1000) 1000
    (2 * cgP + 403318) 2 62640 1 (by omega) le_rfl hC hC1
  obtain ⟨CΛ, hCΛ, habs⟩ := BeyondImp038Ledger.as38_absorb hε (1 + 2)
  have hP0 := BeyondImp038Ledger.as38PotC_nonneg 62640 1
  refine ⟨Cd + (400000 + 11 * (cgL : ℝ)) + BeyondImp038Ledger.as38PotC 62640 1 * CΛ,
    by positivity, fun ε' h0 h1 n hn ctx L hσ hΔ hB hv ↦ ?_⟩
  have hΔ1 : 1 ≤ ctx.Δ := hΔ ▸ p38Delta_pos hn
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, by omega⟩⟩

  have hR : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then chR38 C C1 ε' cgP ctx L u j else 0) : ℕ) : ℝ)) ≤
      Cd * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) :=
    hd ε' h0 h1 n hn ctx L hσ hΔ hB hv (selected35 ctx L)
      (fun _ u j ↦ chR38 C C1 ε' cgP ctx L u j)
      (fun _ u j ↦ roundDet37 (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000)
          (2 * cgP + 403318) 2 ctx L j +
        5 * round37Coef (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000)
          (2 * cgP + 403318) 2 n * retainedRuns38 ctx L j u)
      (fun _ u j ↦ retainedRuns38 ctx L j u) (fun _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ le_of_eq (by unfold chR38; ring))
      (fun _ _ ↦ rfl) (fun _ _ ↦ Nat.zero_le _) (fun _ _ _ _ ↦ le_rfl)
      (hruns_rest38 ctx L (by omega) hΔ1 hv) (fun _ ↦ false)

  have e : (fun u : Draws33 ctx ↦ ((loopCost38 C C1 ε' cgP cgL ctx L u : ℕ) : ℝ)) =
      fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then chR38 C C1 ε' cgP ctx L u j else 0) : ℕ) : ℝ) +
        (((nsInitCost38 n L ctx.Δ : ℕ) : ℝ) + ((cgL * (ctx.activeRounds + 1) : ℕ) : ℝ) +
          ((BeyondImp038DenseCallSpec.potCoef38 62640 1 n *
            BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ : ℕ) : ℝ)) := by
    funext u
    unfold loopCost38
    push_cast
    ring
  rw [e, uavg_add, uavg_const]
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := BeyondImp038Ledger.as38_param_facts hn
  rw [← hΔ] at hYD hDY
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hWW : (n : ℝ) ^ ((15 : ℝ) / 8) ≤ (n : ℝ) ^ ((15 : ℝ) / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)

  have tA : ((nsInitCost38 n L ctx.Δ : ℕ) : ℝ) ≤ 400000 * (n : ℝ) ^ ((15 : ℝ) / 8) := by
    have h := nsInitCost38_le L (D := ctx.Δ) (by omega) hv.G_le
    have h' : ((nsInitCost38 n L ctx.Δ : ℕ) : ℝ) ≤
        40000 * (((ctx.Δ : ℝ)) ^ 2 + 1) * ((n : ℝ) + 1) := by exact_mod_cast h
    rw [hW]
    have D0 : (0 : ℝ) ≤ ctx.Δ := Nat.cast_nonneg _
    have hD2 : ((ctx.Δ : ℝ)) ^ 2 ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by
      calc ((ctx.Δ : ℝ)) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ D0 hDY 2
        _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
    have hY2 : 1 ≤ ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := one_le_pow₀ hY1
    have m1 : ((ctx.Δ : ℝ)) ^ 2 + 1 ≤ 5 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by linarith
    have m2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 := by rw [← hN]; linarith
    have m3 := mul_le_mul m1 m2 (by linarith) (by positivity)
    have e3 : 5 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 * (2 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 8) =
        10 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 10 := by ring
    have m4 : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 10 ≤ ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 15 :=
      pow_le_pow_right₀ hY1 (by norm_num)
    linarith [h', m3, e3, m4]

  have tB : ((cgL * (ctx.activeRounds + 1) : ℕ) : ℝ) ≤
      11 * (cgL : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 8) := by
    have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
    have m4 : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 15 := by
      simpa using pow_le_pow_right₀ hY1 (by norm_num : 1 ≤ 15)
    have hA1 : (ctx.activeRounds : ℝ) + 1 ≤ 11 * (n : ℝ) ^ ((15 : ℝ) / 8) := by
      rw [hW]; nlinarith
    have c0 : (0 : ℝ) ≤ cgL := Nat.cast_nonneg _
    push_cast
    nlinarith

  have tC : ((BeyondImp038DenseCallSpec.potCoef38 62640 1 n *
      BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ : ℕ) : ℝ) ≤
      BeyondImp038Ledger.as38PotC 62640 1 * CΛ * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
    have hp : ((BeyondImp038DenseCallSpec.potCoef38 62640 1 n *
        BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ : ℕ) : ℝ) ≤
        BeyondImp038Ledger.as38PotC 62640 1 * ((n : ℝ) ^ (0 : ℝ) * (Real.log n + 1) ^ (1 + 2) *
          (n : ℝ) ^ ((15 : ℝ) / 8)) := by
      rw [hσ]
      exact BeyondImp038Ledger.as38_pot_le 62640 1 le_rfl hn hΔ
    have ha := mul_le_mul_of_nonneg_left (habs n hn 0 le_rfl (by positivity)) hP0
    linarith
  have c0 : (0 : ℝ) ≤ cgL := Nat.cast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left hWW (by positivity : (0 : ℝ) ≤ 400000 + 11 * cgL)
  nlinarith

public theorem mn38_loop_expected_le {ε : ℝ} (hε : 0 < ε) (cgP cgL : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 →
      ∀ {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n},
      Main38At point σ0 L →
      ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
          (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
            ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
              ((loopCost38 C C1 ε' cgP cgL (main38Ctx point L) L u : ℕ) : ℝ))) ≤
        ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := by
  obtain ⟨Cl, hCl, h⟩ := loopCost38_expected_asymptotic hε cgP cgL hC hC1
  refine ⟨Cl, hCl, fun ε' h0 h1 n point σ0 L M ↦ ?_⟩
  obtain ⟨pos, -⟩ := M.sampler
  have hb := h ε' h0 h1 n pos (main38Ctx point L) L rfl rfl M.boundary M.static.valid
  calc ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
          (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
            ENNReal.ofReal (uavg (fun u : Draws33 (main38Ctx point L) ↦
              ((loopCost38 C C1 ε' cgP cgL (main38Ctx point L) L u : ℕ) : ℝ)))
      ≤ ∑ t : Fin (table74Len (main38Ctx point L)) → Bool,
          (∏ j, bernProb n ((main38Ctx point L).Δ ^ 2) (t j)) *
            ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _
    _ = ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := by
        rw [← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn38_mainPath_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cgP cgL : ℕ, 2000 ≤ cgP → 16 ≤ cgL →
    ∃ Cl : ℝ, 0 ≤ Cl ∧
    ∀ {n : ℕ} (point : Input n) {initial : MachineState (wordWidth 96 n)},
      initialState (wordWidth 96 n) point = some initial →
    ∀ {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n},
      (∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0)) →
      Main38At point σ0 L →
      (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC (ε / 4) (by positivity)
  refine ⟨C, C1, Cpos, C1pos, fun cgP cgL hcg h16 ↦ ?_⟩
  obtain ⟨Cl, hCl, h⟩ := mn38_loop_expected_le hε cgP cgL Cpos.le C1pos.le
  refine ⟨Cl, hCl, ?_⟩
  intro n point initial init k0 σ0 L run M
  obtain ⟨F1, F2, F5, ex⟩ := mn38_mainPath_concrete' hcg h16 rep Cpos.le C1pos lin point init run M
  exact ⟨F1, F2, F5, ex.trans (add_le_add le_rfl (h (ε / 4) (by positivity) le_rfl M))⟩

end Expect

end BeyondImp038LoopCharge

#print axioms BeyondImp038LoopCharge.rounds38_specIdle
#print axioms BeyondImp038LoopCharge.round38_le_chR38
#print axioms BeyondImp038LoopCharge.good38_main
#print axioms BeyondImp038LoopCharge.Loop38ChargedAt.on
#print axioms BeyondImp038LoopCharge.loop38ChargedOn_of
#print axioms BeyondImp038LoopCharge.loop38ChargeOn_idle
#print axioms BeyondImp038LoopCharge.loop38ChargedOn_concrete
#print axioms BeyondImp038LoopCharge.mn38_rest_freeOn
#print axioms BeyondImp038LoopCharge.mn38_stageOn
#print axioms BeyondImp038LoopCharge.mn38_mainPathOn
#print axioms BeyondImp038LoopCharge.mn38_mainPath_splitOn
#print axioms BeyondImp038LoopCharge.mn38_mainPath_concrete'
#print axioms BeyondImp038LoopCharge.loopCost38_expected_asymptotic
#print axioms BeyondImp038LoopCharge.mn38_loop_expected_le
#print axioms BeyondImp038LoopCharge.mn38_mainPath_asymptotic
