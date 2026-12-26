module

public import BeyondImp038LoopChargeAudit
public import BeyondImp037PrefixAudit
public import ImprovedTarget15
import all BeyondImp034PrefixAudit
import all RealRam
import all BaselineTarget

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Target

open Finset BaselineAudit ImproveAudit BeyondImp035Param BeyondImp036Param BeyondImp037Param
  UDG UDG.Ram UDG.Spec MeasureTheory
open BeyondImp035Partition BeyondImp035Small BeyondImp035SmallCost BeyondImp034Prefix
  BeyondImp035Prefix BeyondImp037SmPiece BeyondImp037SmallBridge BeyondImp037Small
  BeyondImp037Ledger BeyondImp037Total BeyondImp037Prefix BeyondImp034Stage
  BeyondImp038Param BeyondImp038SmallBound BeyondImp038Stage
open scoped ENNReal

section Bounds

public theorem main38Prefix_eq_geom :
    main38Prefix = .seq (setup74Program 128 128) (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr38Patch 128) (iteCell dir74N main74Zero main37Geom)))) :=
  rfl

@[expose] public def prefixSteps38 (n : ℕ) : ℕ :=
  BeyondImp038Ledger.setupSteps38 n + geomSteps74 n + produceSteps38 n +
    pr38SmallStepsOf cSm37 (p38Delta n) n + 27

@[expose] public def earlySteps38 (n : ℕ) : ℕ :=
  BeyondImp038Ledger.setupSteps38 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def lateEarlySteps38 (n : ℕ) : ℕ :=
  BeyondImp038Ledger.setupSteps38 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early38 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p38Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

public theorem small38_le_exact {n : ℕ} (h : smallFlag74 n (p38Delta n) ≠ 0) :
    n ≤ 2136 ^ 8 := by
  by_contra hc
  exact h (p38t_main_iff.mpr (not_le.mp hc))

public theorem main38_flag_disclosure :
    (∀ n : ℕ, smallFlag74 n (p38Delta n) = 0 ↔ 2136 ^ 8 < n) ∧
      smallFlag74 (2136 ^ 8) (p38Delta (2136 ^ 8)) = 1 ∧
      smallFlag74 (2136 ^ 8 + 1) (p38Delta (2136 ^ 8 + 1)) = 0 ∧
      2136 ^ 8 < p38tN0 ∧
      (∀ n : ℕ, p38tN0 ≤ n → smallFlag74 n (p38Delta n) = 0) :=
  ⟨fun _ ↦ p38t_main_iff, p38t_smallFlag_2136_pow, p38t_smallFlag_2136_pow_succ,
    p38t_2136_pow_lt_p38tN0, fun _ h ↦ p38t_smallFlag_of_threshold h⟩

end Bounds

section Helpers

private theorem pf38_setupDir38X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir38X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir38X m' n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have hKB : cstackBase ≤ bfsPrivate74 n + bp74Spare n := by
    unfold cstackBase bfsPrivate74; omega
  have cs : cstackBase ≤ 2 ^ wordWidth 96 n := by unfold cstackBase; omega
  obtain ⟨s1, s2⟩ := f.same_dir (by norm_num) hKB
  have rd : ∀ a v, 192 ≤ a → a < 210 → Holds m a v → Holds m' a v := fun a v la ua hv ↦
    hv.of_same s1 (by omega) (by unfold low74Dir; omega) (by unfold dir74Disc; omega)
  refine ⟨⟨f.dir74 (by norm_num) hKB cs h.dir, rd _ _ (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) h.rho, rd _ _ (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) h.bits, rd _ _ (by decide) (by decide) h.small⟩, ?_⟩
  exact h.extra.of_same s2 (by unfold dir74Disc; omega) (by unfold cstackBase; omega)
    (by unfold cstackBase at cs; omega)

private theorem pf38_setupStages {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k σq, (∀ {k' : ℕ} {out : Outcome (wordWidth 96 n)},
        Exec tape (iteCell dir74N main74Zero main37Geom) σq 0 k' out →
        Exec tape main38Prefix initial.store 0 (k + k') out) ∧
      SetupDir38X σq.memory n ∧
      InputAt σq.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k ≤ BeyondImp038Ledger.setupSteps38 n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, e1, setup1, input1, -, -, -, -, -, -, hk1⟩ :=
    setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init tape 0
      initial.store rfl
  obtain ⟨kp, σp, ep, setupP, frameP, hkp⟩ :=
    pr31Patch_spec (C := 128) (by norm_num) setup1 tape 0 σ1 rfl
  obtain ⟨kx, σx, ex, extraX, frameX, hkx⟩ := setup31Extra_stage n σp.memory setupP tape 0 σp rfl
  have setupX : SetupDir31X σx.memory n :=
    ⟨setupP.of_extraFrame frameX (by unfold cstackBase; omega), extraX⟩
  obtain ⟨kq, σq, eq, setupQ, frameQ, hkq⟩ :=
    pr38Patch_spec_X' (C := 128) (by norm_num) setupX tape 0 σx rfl
  refine ⟨k1 + (kp + (kx + kq)), σq, fun {k' out} h ↦ ?_, setupQ,
    pf34_inputAt_of_patch (pf34_inputAt_of_extra (pf34_inputAt_of_patch input1 frameP) frameX)
      frameQ, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (Exec.seqNormal eq h)))
    rw [show k1 + (kp + (kx + (kq + k'))) = k1 + (kp + (kx + kq)) + k' by omega] at run
    exact run
  · unfold BeyondImp038Ledger.setupSteps38 patchSteps31
    omega

end Helpers

section Tail

public theorem main38Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early38 point ∧
      ∃ k, Exec tape main37Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early38 point ∧ ∃ k σ0 L, Exec tape main37Dict σ c k (.normal σ0 c) ∧
        Main38At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps38 n + pr38SmallStepsOf cSm37 (p38Delta n) n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir38X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p38Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main37Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p38Delta n) = 0
  · rcases pr38Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨nc, k, e, hk⟩ | ⟨k, σ0, L, e, M, hk⟩
    · left
      refine ⟨Or.inr (Or.inr (Or.inr nc)), _, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
      unfold dictSteps74
      omega
    · right
      refine ⟨?_, _, σ0, L, Exec.seqNormal e3 ((zero4 main).2 e), M, ?_⟩
      · rintro (h | h | h | h)
        · omega
        · exact h ok
        · exact h main
        · exact h M.conn
      · unfold dictSteps74
        omega
  · left
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p38Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main38Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early38 point ∧
      ∃ k, Exec tape main37Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early38 point ∧ ∃ k σ0 L, Exec tape main37Geom σ c k (.normal σ0 c) ∧
        Main38At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps38 n + pr38SmallStepsOf cSm37 (p38Delta n) n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf38_setupDir38X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main37Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main38Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
      unfold geomSteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
      unfold geomSteps74
      omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main37Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine Or.inl ⟨Or.inr (Or.inl ok), _, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

end Tail

section Prefix

public theorem main38Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early38 point ∧
      ∃ k, Exec tape main38Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps38 n) ∨
    (¬ Early38 point ∧ ∃ k σ0 L, Exec tape main38Prefix initial.store 0 k (.normal σ0 0) ∧
        Main38At point σ0 L ∧ k ≤ prefixSteps38 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf38_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main37Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · left
    obtain ⟨s3, e3, r1, -, -⟩ := loadRankArcControl_exec (σ := s2) (slot := dir74N) (tape := tape)
      (cursor := 0) 1 7 (by unfold dir74N; omega) (by rw [m2]; exact cellQ)
    have step : machineStep #[Instruction.returnFinite 1] (s3.at 0) =
        .ret (((BitVec.ofNat (wordWidth 96 n) n).toNat : ℕ) : ℕ∞) := by
      simp [machineStep, Store.at, r1]
    have val : (((BitVec.ofNat (wordWidth 96 n) n).toNat : ℕ) : ℕ∞) =
        UDG.Spec.exactDiameter point := by
      subst h0
      rw [UDG.Spec.exactDiameter_empty]
      simp
    rw [val] at step
    have runZ : Exec tape main74Zero s2 0 (2 + 1)
        (.returned (UDG.Spec.exactDiameter point)) :=
      Exec.seqNormal e3 (Exec.ret step)
    refine ⟨Or.inl h0, _, glue ((zero2 h0).1 runZ), ?_⟩
    unfold earlySteps38
    omega
  · rcases main38Geom_run point m2 hn setupQ inputQ tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, glue (nz2 (by omega) e), ?_⟩
      unfold earlySteps38
      omega
    · refine Or.inr ⟨ne, _, σ0, L, glue (nz2 (by omega) e), M, ?_⟩
      unfold prefixSteps38
      omega

public theorem main38Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early38 point ∧ ∀ tape, ∃ k, Exec tape main38Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps38 n) ∨
    (¬ Early38 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main38At point σ0 L ∧ k0 ≤ prefixSteps38 n) := by
  by_cases early : Early38 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main38Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main38Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main38_early {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main38Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main38 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main38 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main38 cont).toProgram 96 point tape) ∧
      expectedSteps (main38 cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main38 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main38 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main38_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early38 point ∧
      (∀ tape steps, observe (main38 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main38 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main38 cont).toProgram 96 point tape) ∧
      expectedSteps (main38 cont).toProgram 96 n point ≤ earlySteps38 n) ∨
    (¬ Early38 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main38At point σ0 L ∧ k0 ≤ prefixSteps38 n) := by
  rcases main38Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main38_early cont point init runs⟩
  · exact Or.inr h

end Prefix

section EarlyMain

private theorem pf38Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p38Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main37Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir38X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main37Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr38Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf38Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p38Delta n) = 0) (early : Early38 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main37Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf38_setupDir38X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · have nc : ¬ (UDG.Spec.unitDiskGraph point).Connected := by
      rcases early with h | h | h | h
      · omega
      · exact absurd ok h
      · exact absurd main h
      · exact h
    rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main37Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      pf38Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main37Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main38Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p38Delta n) = 0) (early : Early38 point) (tape : BitTape) :
    ∃ k, Exec tape main38Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps38 n := by
  have hn : 0 < n := p38t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf38_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main37Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  obtain ⟨k, e, hk⟩ := pf38Geom_early_main point m2 hn setupQ inputQ main early tape 0
  refine ⟨_, glue (nz2 (by omega) e), ?_⟩
  unfold lateEarlySteps38
  omega

public theorem main38_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p38Delta n) = 0) (early : Early38 point) :
    expectedSteps (main38 cont).toProgram 96 n point ≤ lateEarlySteps38 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main38_early cont point init fun tape ↦
    main38Prefix_early_main point init main early tape).2.2.2

public theorem lateEarlySteps38_le (n : ℕ) : lateEarlySteps38 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := BeyondImp038Ledger.setupSteps38_le n
  have p := BeyondImp036Asymp.as36_succ_le_bfs n
  have e : lateEarlySteps38 n + setup74Steps n =
      lateEarlySteps74 n + BeyondImp038Ledger.setupSteps38 n := by
    unfold lateEarlySteps38 lateEarlySteps74
    omega
  omega

public theorem lateEarlySteps38_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps38 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := BeyondImp036Asymp.as36_bfs_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : ((lateEarlySteps38 n : ℕ) : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps38_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  nlinarith

public theorem earlySteps38_small_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (p38Delta n) ≠ 0 →
      (earlySteps38 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) := by
  refine ⟨(((Finset.range (2136 ^ 8 + 1)).sup earlySteps38 : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n h ↦ ?_⟩
  have hle : earlySteps38 n ≤ (Finset.range (2136 ^ 8 + 1)).sup earlySteps38 :=
    Finset.le_sup (f := earlySteps38)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (small38_le_exact h)))
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have W1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) :=
    Real.one_le_rpow x1 (by positivity)
  calc (earlySteps38 n : ℝ) ≤ (((Finset.range (2136 ^ 8 + 1)).sup earlySteps38 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) W1

public theorem main38_expected_early_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cont : Stmt) (n : ℕ) (point : Input n), Early38 point →
      expectedSteps (main38 cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε)) := by
  obtain ⟨C1, C10, h1⟩ := lateEarlySteps38_asymptotic hε
  obtain ⟨C2, C20, h2⟩ := earlySteps38_small_asymptotic hε
  refine ⟨C1 + C2, by linarith, fun cont n point early ↦ ?_⟩
  have W0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ C1 + C2 →
      ENNReal.ofReal (a * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε)) ≤
        ENNReal.ofReal ((C1 + C2) * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha W0)
  by_cases main : smallFlag74 n (p38Delta n) = 0
  · refine (main38_expected_early_main cont point main early).trans ?_
    refine le_trans ?_ (mono C1 (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  · obtain ⟨initial, init⟩ := initialState_some74 point
    rcases main38_cases cont point init with ⟨-, -, -, -, hE⟩ | ⟨ne, -⟩
    · refine hE.trans (le_trans ?_ (mono C2 (by linarith)))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h2 n main)
    · exact absurd early ne

end EarlyMain

section Asymp

public theorem pr38SmallSteps_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ n : ℕ, 1 ≤ n →
      (pr38SmallStepsOf cSm37 (p38Delta n) n : ℝ) ≤ Cs * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨Cb, Cb0, hb⟩ := BeyondImp038Ledger.pf38_bdP_asymptotic hε
  have a1 : (1 : ℝ) ≤ (15 : ℝ) / 8 + ε := by linarith [show (1 : ℝ) ≤ 15 / 8 by norm_num]
  have c0 : (0 : ℝ) ≤ (cSm37 : ℝ) := Nat.cast_nonneg _
  have K0 : 0 ≤ (cSm37 : ℝ) * 219618 * Cb + 115 := by positivity
  refine ⟨((cSm37 : ℝ) * 219618 * Cb + 115) * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε), by positivity,
    fun n hn ↦ ?_⟩
  refine BeyondImp036Asymp.as36_succ_to_n (by linarith) K0 hn ?_
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le x1 a1
    rwa [Real.rpow_one] at this
  have h1 := hb n
  have e : pr38SmallStepsOf cSm37 (p38Delta n) n =
      cSm37 * (219618 * ((24 * n * Nat.clog 2 (n + 2) / p38Delta n) * bfsSteps74 1 n)) +
        108 * n + 115 := rfl
  rw [e]
  generalize 24 * n * Nat.clog 2 (n + 2) / p38Delta n = B at h1 ⊢
  generalize bfsSteps74 1 n = F at h1 ⊢
  generalize ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε) = W at h1 hW ⊢
  push_cast
  have m := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (cSm37 : ℝ) * 219618)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

public theorem prefixSteps38_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (prefixSteps38 n : ℝ) ≤ C * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨Cp, Cp0, hp⟩ := BeyondImp038Ledger.as38_produce_le hε
  obtain ⟨Cg, Cg0, hg⟩ := BeyondImp038Ledger.as38_setupGeom_le hε
  obtain ⟨Cs, Cs0, hs⟩ := pr38SmallSteps_le hε
  refine ⟨Cp + Cg + Cs, by positivity, fun n hn ↦ ?_⟩
  have ep : produceSteps38 n = BeyondImp038Ledger.produceSteps38 n := rfl
  have e : (prefixSteps38 n : ℝ) =
      ((BeyondImp038Ledger.setupSteps38 n + geomSteps74 n + 27 : ℕ) : ℝ) +
        (BeyondImp038Ledger.produceSteps38 n : ℝ) +
          (pr38SmallStepsOf cSm37 (p38Delta n) n : ℝ) := by
    unfold prefixSteps38
    rw [ep]
    push_cast
    ring
  rw [e]
  have h1 := hp n hn
  have h2 := hg n hn
  have h3 := hs n hn
  have e2 : (Cp + Cg + Cs) * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) =
      Cp * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) + Cg * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) +
        Cs * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by ring
  rw [e2]
  linarith

public theorem mn38_overhead_le {n : ℕ} (hn : 1 ≤ n) (point : Input n) (L : StaticData74 n) :
    (((33 * table74Len (main38Ctx point L) + 1) + 16 +
        draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ) ≤
      29200 * (n : ℝ) ^ ((15 : ℝ) / 8) := by
  have h := BeyondImp038Ledger.as38_overhead_le hn 0 (main38Ctx point L) rfl rfl
  have e : (33 * table74Len (main38Ctx point L) + 1) + 16 +
        draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) =
      overhead37 0 (main38Ctx point L) := by
    unfold overhead37 draw33Nat
    ring
  rw [e]
  simpa using h

end Asymp

section Final

public theorem main38Full_cases (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cgP cgL : ℕ, 2000 ≤ cgP → 16 ≤ cgL →
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ {n : ℕ} (point : Input n),
    (Early38 point ∧
      (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤ earlySteps38 n) ∨
    (¬ Early38 point ∧ ∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      Main38At point σ0 L ∧ k0 ≤ prefixSteps38 n ∧
      (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) ∧
      expectedSteps main38Full.toProgram 96 n point ≤
        ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε))) := by
  obtain ⟨C, C1, hC, hC1, h⟩ := BeyondImp038LoopCharge.mn38_mainPath_asymptotic ε hε
  refine ⟨C, C1, hC, hC1, fun cgP cgL hcg h16 ↦ ?_⟩
  obtain ⟨Cl, hCl, hp⟩ := h cgP cgL hcg h16
  refine ⟨Cl, hCl, fun {n} point ↦ ?_⟩
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main38_cases cont38 point init with h | ⟨ne, k0, σ0, L, run, M, hk0⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne, k0, σ0, L, M, hk0, hp point init run M⟩

public theorem main38Full_F125 {n : ℕ} (point : Input n) :
    (∀ tape steps, observe main38Full.toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ tape steps time result, observe main38Full.toProgram 96 point tape steps =
      .returned result time → result = UDG.Spec.exactDiameter point) ∧
    (∀ᵐ tape ∂fairTape, Returns main38Full.toProgram 96 point tape) := by
  obtain ⟨C, C1, -, -, h⟩ := main38Full_cases 1 one_pos
  obtain ⟨Cl, -, h⟩ := h 2000 16 le_rfl (by norm_num)
  rcases h point with ⟨-, F1, F2, F5, -⟩ | ⟨-, -, -, -, -, -, F1, F2, F5, -⟩
  · exact ⟨F1, F2, F5⟩
  · exact ⟨F1, F2, F5⟩

public theorem main38Full_expected_finite (n : ℕ) (point : Input n) :
    expectedSteps main38Full.toProgram 96 n point < ⊤ := by
  obtain ⟨C, C1, -, -, h⟩ := main38Full_cases 1 one_pos
  obtain ⟨Cl, -, h⟩ := h 2000 16 le_rfl (by norm_num)
  rcases h point with ⟨-, -, -, -, ex⟩ | ⟨-, k0, σ0, L, -, -, -, -, -, ex⟩
  · exact lt_of_le_of_lt ex (ENNReal.natCast_lt_top _)
  · exact lt_of_le_of_lt ex
      (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ENNReal.ofReal_lt_top⟩)

public theorem main38Full_expected_uniform15_8 :
    UDG.Improvement.UniformExpectedBound15_8 (expectedSteps main38Full.toProgram 96) := by
  intro ε hε
  obtain ⟨C, C1, -, -, h⟩ := main38Full_cases ε hε
  obtain ⟨Cl, hCl, hcases⟩ := h 2000 16 le_rfl (by norm_num)
  obtain ⟨Cp, hCp, hPre⟩ := prefixSteps38_le hε
  obtain ⟨Ce, hCe, hEarly⟩ := main38_expected_early_asymptotic hε
  have a0 : 0 ≤ (15 : ℝ) / 8 + ε := by positivity
  have h2a : 0 ≤ Ce * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε) := by positivity
  refine ⟨Cp + 29200 + Cl + Ce * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε) + 1, by positivity, 1,
    fun n hn point ↦ ?_⟩
  have Z0 : 0 ≤ (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by positivity
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mono : ∀ b : ℝ, b ≤ Cp + 29200 + Cl + Ce * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε) + 1 →
      ENNReal.ofReal (b * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) ≤
        ENNReal.ofReal ((Cp + 29200 + Cl + Ce * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε) + 1) *
          (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := fun b hb ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb Z0)
  rcases hcases point with ⟨early, -, -, -, -⟩ | ⟨-, k0, σ0, L, M, hk0, -, -, -, ex⟩
  ·
    have hE : expectedSteps main38Full.toProgram 96 n point ≤
        ENNReal.ofReal (Ce * ((n : ℝ) + 1) ^ ((15 : ℝ) / 8 + ε)) := hEarly cont38 n point early
    refine hE.trans (le_trans (ENNReal.ofReal_le_ofReal ?_)
      (mono (Ce * (2 : ℝ) ^ ((15 : ℝ) / 8 + ε)) (by linarith)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (BeyondImp035Thm.succ_rpow_le_two_rpow_mul hn a0) hCe
  ·
    have hO := mn38_overhead_le hn point L
    have hP := hPre n hn
    have hk : (k0 : ℝ) ≤ prefixSteps38 n := by exact_mod_cast hk0
    have hWW : (n : ℝ) ^ ((15 : ℝ) / 8) ≤ (n : ℝ) ^ ((15 : ℝ) / 8 + ε) :=
      Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
    have hcR : ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
          draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ) ≤
        (Cp + 29200) * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
      have e : ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ) =
          (k0 : ℝ) + (((33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ) := by
        push_cast; ring
      rw [e]
      nlinarith
    have Y0 : 0 ≤ Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by positivity
    calc expectedSteps main38Full.toProgram 96 n point
        ≤ ((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := ex
      _ = ENNReal.ofReal ((((k0 + (33 * table74Len (main38Ctx point L) + 1) + 16 +
            draw33Nat n ((main38Ctx point L).Δ ^ 2) + (23 * n + 24) : ℕ) : ℝ)) +
            Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) Y0, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((Cp + 29200 + Cl) * (n : ℝ) ^ ((15 : ℝ) / 8 + ε)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ _ := mono (Cp + 29200 + Cl) (by linarith)

end Final

public theorem final38_program_eq :
    main38Full.toProgram =
      (Stmt.seq (prefixWith (pr38Patch 128) small37) (.seq (bernFamilyProgram low74Sampler)
        (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
          (.seq fillPos31 (.seq (.seq BeyondImp038NsInit.nsInitAll38
            (rounds31Of (BeyondImp037Driver.round37DriverOf
              (BeyondImp037Views.round37Views bfs74) bfs74 BeyondImp038Piece.piece38)))
            main74Ret)))))).toProgram :=
  rfl

public theorem exactDiameterLasVegas15_8_named :
    UDG.Improvement.ExactDiameterLasVegas15_8 :=
  ⟨main38Full.toProgram, 96, by norm_num,
    fun _ point ↦ (main38Full_F125 point).1,
    fun _ point ↦ (main38Full_F125 point).2.1,
    fun _ point ↦ machineRuntime_measurable _ _ point,
    fun _ point ↦ measurableSet_returns _ _ point,
    fun _ point ↦ (main38Full_F125 point).2.2,
    main38Full_expected_finite,
    main38Full_expected_uniform15_8⟩

public theorem exactDiameterLasVegas17_9_of_15_8 :
    UDG.Improvement.ExactDiameterLasVegas17_9 :=
  UDG.Improvement.improved15_implies_improved17 exactDiameterLasVegas15_8_named

end BeyondImp038Target

#print axioms BeyondImp038Target.main38Prefix_eq_geom
#print axioms BeyondImp038Target.small38_le_exact
#print axioms BeyondImp038Target.main38_flag_disclosure
#print axioms BeyondImp038Target.main38Dict_run
#print axioms BeyondImp038Target.main38Geom_run
#print axioms BeyondImp038Target.main38Prefix_run
#print axioms BeyondImp038Target.main38Prefix_cases
#print axioms BeyondImp038Target.main38_early
#print axioms BeyondImp038Target.main38_cases
#print axioms BeyondImp038Target.main38Prefix_early_main
#print axioms BeyondImp038Target.main38_expected_early_main
#print axioms BeyondImp038Target.lateEarlySteps38_le
#print axioms BeyondImp038Target.lateEarlySteps38_asymptotic
#print axioms BeyondImp038Target.earlySteps38_small_asymptotic
#print axioms BeyondImp038Target.main38_expected_early_asymptotic
#print axioms BeyondImp038Target.pr38SmallSteps_le
#print axioms BeyondImp038Target.prefixSteps38_le
#print axioms BeyondImp038Target.mn38_overhead_le
#print axioms BeyondImp038Target.main38Full_cases
#print axioms BeyondImp038Target.main38Full_F125
#print axioms BeyondImp038Target.main38Full_expected_finite
#print axioms BeyondImp038Target.main38Full_expected_uniform15_8
#print axioms BeyondImp038Target.final38_program_eq
#print axioms BeyondImp038Target.exactDiameterLasVegas15_8_named
#print axioms BeyondImp038Target.exactDiameterLasVegas17_9_of_15_8
