module

public import Imp13ProbeAudit
public import Imp12Param31ThresholdAudit
public import Thm74AsymptoticAudit
import all RealRam
import all BaselineTarget

namespace ImproveAudit

open BaselineAudit UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def main31Prefix : Stmt :=
  .seq (setup74Program 128 128) (.seq (pr31Patch 128) (iteCell dir74N main74Zero main74Geom))

@[expose] public def main31 (cont : Stmt) : Stmt :=
  .seq main31Prefix (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def patchSteps31 (n : ℕ) : ℕ := 45 * p31Delta n + 121

@[expose] public def prefixSteps31 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + geomSteps74 n + produceSteps31 n + pr31SmallSteps n + 27

@[expose] public def earlySteps31 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def lateEarlySteps31 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early31 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p31Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

@[expose, reducible] public noncomputable def main31Ctx {n : ℕ} (point : Input n)
    (L : StaticData74 n) : Section74Context n :=
  Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p31Delta n)

public structure Main31At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p31Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main31Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main31Ctx point L))
  static : Static74 σ0.memory (main31Ctx point L) L
  ready : BfsReady74 (main31Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main31Ctx point L).E (L.smallEccMax (main31Ctx point L).graph (main31Ctx point L).Δ))
  boundary : L.B * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2)

public theorem Main31At.ofPr31 {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Pr31MainAt point σ0 L) : Main31At point σ0 L :=
  ⟨M.main, M.conn, M.bern, M.static, M.ready, M.answer, M.boundary⟩

public theorem Main31At.sampler {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main31At point σ0 L) :
    0 < n ∧ (main31Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main31Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main31Ctx point L) ≤ regionBase n .staticData := by
  have le : (main31Ctx point L).Δ ^ 2 ≤ n := p31t_main_sq_le M.main
  exact ⟨p31t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem main31_flag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p31Delta n) = 0 :=
  p31t_smallFlag_of_threshold hn

public theorem early31_iff_of_main {n : ℕ} (point : Input n)
    (main : smallFlag74 n (p31Delta n) = 0) :
    Early31 point ↔ (¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
      ¬ (UDG.Spec.unitDiskGraph point).Connected) := by
  have h2 := p31t_main_two_le main
  constructor
  · rintro (h | h | h | h)
    · omega
    · exact Or.inl h
    · exact absurd main h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

private theorem pf31_iteCell_holds {w slot a : ℕ} {x y : Stmt} {σ : Store w} (tape : BitTape)
    (c : ℕ) (fits : slot < 2 ^ w) (afits : a < 2 ^ w) (cell : Holds σ.memory slot a) :
    ∃ s : Store w, s.memory = σ.memory ∧
      (a = 0 →
        (∀ {k : ℕ} {r : ℕ∞}, Exec tape x s c k (.returned r) →
          Exec tape (iteCell slot x y) σ c (k + 3) (.returned r)) ∧
        (∀ {k : ℕ} {σ' : Store w} {c' : ℕ}, Exec tape x s c k (.normal σ' c') →
          Exec tape (iteCell slot x y) σ c (k + 4) (.normal σ' c'))) ∧
      (a ≠ 0 → ∀ {k : ℕ} {out : Outcome w}, Exec tape y s c k out →
          Exec tape (iteCell slot x y) σ c (k + 3) out) := by
  obtain ⟨s, e, r0, m, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := c)
    0 7 fits cell
  refine ⟨s, m, fun ha ↦ ⟨fun {k r} h ↦ ?_, fun {k σ' c'} h ↦ ?_⟩, fun ha {k out} h ↦ ?_⟩
  · subst ha
    have run := Exec.seqNormal e (Exec.iteZeroReturned (x := x) (y := y) (by rw [r0]; rfl) h)
    rw [show 2 + (k + 1) = k + 3 by omega] at run
    exact run
  · subst ha
    have run := Exec.seqNormal e (Exec.iteZeroNormal (x := x) (y := y) (by rw [r0]; rfl) h)
    rw [show 2 + (k + 2) = k + 4 by omega] at run
    exact run
  · have run := Exec.seqNormal e (Exec.iteNonzero (x := x) (y := y) r0
      (ofNat_word_ne_zero (by omega) afits) h)
    rw [show 2 + (k + 1) = k + 3 by omega] at run
    exact run

private theorem pf31_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

private theorem pf31_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : Pr31PatchFrame 128 m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine ⟨(f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      h.size, fun j hj ↦ ?_⟩
  exact (f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      (h.coords j hj)

public theorem SetupDir31.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir31 m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir31 m' n := by
  have rd : ∀ {a v : ℕ}, Holds m a v → 192 ≤ a → a < 256 → Holds m' a v := fun hv la ua ↦
    Holds.of_same hv s (by unfold cstackBase at fits; omega) (by unfold low74Dir; omega)
      (by unfold cstackBase; omega)
  exact ⟨h.dir.of_same s fits, rd h.width (by decide) (by decide),
    rd h.rho (by decide) (by decide), rd h.A (by decide) (by decide),
    rd h.bits (by decide) (by decide), rd h.small (by decide) (by decide)⟩

private theorem pf31_setupDir31_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir31 m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir31 m' n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have hKB : cstackBase ≤ bfsPrivate74 n + bp74Spare n := by
    unfold cstackBase bfsPrivate74; omega
  have cs : cstackBase ≤ 2 ^ wordWidth 96 n := by unfold cstackBase; omega
  obtain ⟨s1, -⟩ := f.same_dir (by norm_num) hKB
  have rd : ∀ a v, 192 ≤ a → a < 210 → Holds m a v → Holds m' a v := fun a v la ua hv ↦
    hv.of_same s1 (by omega) (by unfold low74Dir; omega) (by unfold dir74Disc; omega)
  exact ⟨f.dir74 (by norm_num) hKB cs h.dir, rd _ _ (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) h.rho, rd _ _ (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) h.bits, rd _ _ (by decide) (by decide) h.small⟩

private theorem pf31_setupPatch {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k1 σ1 kp σp, Exec tape (setup74Program 128 128) initial.store 0 k1 (.normal σ1 0) ∧
      Exec tape (pr31Patch 128) σ1 0 kp (.normal σp 0) ∧ SetupDir31 σp.memory n ∧
      InputAt σp.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k1 ≤ setup74Steps n ∧ kp ≤ patchSteps31 n := by
  obtain ⟨k1, σ1, e1, setup1, input1, -, -, -, -, -, -, hk1⟩ :=
    setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init tape 0
      initial.store rfl
  obtain ⟨kp, σp, ep, setupP, frameP, hkp⟩ :=
    pr31Patch_spec (C := 128) (by norm_num) setup1 tape 0 σ1 rfl
  exact ⟨k1, σ1, kp, σp, e1, ep, setupP, pf31_inputAt_of_patch input1 frameP, hk1, hkp⟩

public theorem main31Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early31 point ∧
      ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main74Dict σ c k (.normal σ0 c) ∧
        Main31At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps31 n + pr31SmallSteps n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir31 σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf31_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p31Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf31_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p31Delta n) = 0
  · rcases pr31Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨nc, k, e, hk⟩ | ⟨k, σ0, L, e, M, hk⟩
    · left
      refine ⟨Or.inr (Or.inr (Or.inr nc)), _, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
      unfold dictSteps74
      omega
    · right
      refine ⟨?_, _, σ0, L, Exec.seqNormal e3 ((zero4 main).2 e), Main31At.ofPr31 M, ?_⟩
      · rintro (h | h | h | h)
        · omega
        · exact h ok
        · exact h main
        · exact h M.conn
      · unfold dictSteps74
        omega
  · left
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p31Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main31Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early31 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main31At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps31 n + pr31SmallSteps n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf31_setupDir31_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf31_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main31Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
      unfold geomSteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
      unfold geomSteps74
      omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine Or.inl ⟨Or.inr (Or.inl ok), _, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main31Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early31 point ∧
      ∃ k, Exec tape main31Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main31Prefix initial.store 0 k (.normal σ0 0) ∧
        Main31At point σ0 L ∧ k ≤ prefixSteps31 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, kp, σp, e1, ep, setupP, inputP, hk1, hkp⟩ :=
    pf31_setupPatch point init tape
  have cellP : Holds σp.memory dir74N n := setupP.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := pf31_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellP
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · left
    obtain ⟨s3, e3, r1, -, -⟩ := loadRankArcControl_exec (σ := s2) (slot := dir74N) (tape := tape)
      (cursor := 0) 1 7 (by unfold dir74N; omega) (by rw [m2]; exact cellP)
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
    refine ⟨Or.inl h0, _, Exec.seqNormal e1 (Exec.seqNormal ep ((zero2 h0).1 runZ)), ?_⟩
    unfold earlySteps31
    omega
  · rcases main31Geom_run point m2 hn setupP inputP tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e1 (Exec.seqNormal ep (nz2 (by omega) e)), ?_⟩
      unfold earlySteps31
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e1 (Exec.seqNormal ep (nz2 (by omega) e)),
        M, ?_⟩
      unfold prefixSteps31
      omega

public theorem main31Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early31 point ∧ ∀ tape, ∃ k, Exec tape main31Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n) ∨
    (¬ Early31 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main31Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main31At point σ0 L ∧ k0 ≤ prefixSteps31 n) := by
  by_cases early : Early31 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main31Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main31Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main31_early {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main31Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n) :
    (∀ tape steps, observe (main31 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31 cont).toProgram 96 point tape) ∧
      expectedSteps (main31 cont).toProgram 96 n point ≤ earlySteps31 n := by
  have full : ∀ tape, ∃ k, Exec tape (main31 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps31 n := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main31 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (earlySteps31 n : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = earlySteps31 n := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main31_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main31Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main31At point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main31 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31 cont).toProgram 96 point tape) ∧
      expectedSteps (main31 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main31Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
            (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main31Prefix (main31 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main31_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main31Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main31At point σ0 L)
    (C : (Fin (table74Len (main31Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main31 cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main31Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
          (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 main31Prefix (main31 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C continues
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main31_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early31 point ∧
      (∀ tape steps, observe (main31 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31 cont).toProgram 96 point tape) ∧
      expectedSteps (main31 cont).toProgram 96 n point ≤ earlySteps31 n) ∨
    (¬ Early31 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main31Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main31At point σ0 L ∧ k0 ≤ prefixSteps31 n) := by
  rcases main31Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main31_early cont point init runs⟩
  · exact Or.inr h

private theorem pf31Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p31Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir31 σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf31_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf31_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr31Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf31Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf31_setupDir31_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf31_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · have nc : ¬ (UDG.Spec.unitDiskGraph point).Connected := by
      rcases early with h | h | h | h
      · omega
      · exact absurd ok h
      · exact absurd main h
      · exact h
    rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      pf31Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf31_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main31Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) (tape : BitTape) :
    ∃ k, Exec tape main31Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps31 n := by
  have hn : 0 < n := p31t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, kp, σp, e1, ep, setupP, inputP, hk1, hkp⟩ :=
    pf31_setupPatch point init tape
  have cellP : Holds σp.memory dir74N n := setupP.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf31_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellP
  obtain ⟨k, e, hk⟩ := pf31Geom_early_main point m2 hn setupP inputP main early tape 0
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal ep (nz2 (by omega) e)), ?_⟩
  unfold lateEarlySteps31
  omega

public theorem main31_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p31Delta n) = 0) (early : Early31 point) :
    expectedSteps (main31 cont).toProgram 96 n point ≤ lateEarlySteps31 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  have full : ∀ tape, ∃ k, Exec tape (main31 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps31 n := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := main31Prefix_early_main point init main early tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main31 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (lateEarlySteps31 n : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = lateEarlySteps31 n := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem pf31_delta_le_two_Z (n : ℕ) :
    (p31Delta n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) := by
  have h1 := p31Delta_lt_Y_add_one n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 16) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) :=
    Real.rpow_le_rpow n0 (by linarith) (by norm_num)
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  linarith

private theorem pf31_Z_pow (n k : ℕ) :
    (((n : ℝ) + 1) ^ ((1 : ℝ) / 16)) ^ k = ((n : ℝ) + 1) ^ ((k : ℝ) / 16) := by
  have x0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul x0]
  congr 1
  ring

public theorem pf31_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pr31_bdCount_rpow_le n
  have hsq : (bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
    have m1 := mul_le_mul hP hP P0 (by positivity)
    calc _ ≤ (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) * (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) := m1
      _ = C ^ 2 * (((n : ℝ) + 1) ^ (1 + ε / 2) * ((n : ℝ) + 1) ^ (1 + ε / 2)) := by ring
      _ = C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
          rw [← Real.rpow_add x0]
          congr 2
          ring
  have hsplit : ((n : ℝ) + 1) ^ (2 + ε) =
      ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 16)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem pr31SmallSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (pr31SmallSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨Cb, Cb0, hCb⟩ := pf31_bdP_asymptotic hε
  refine ⟨10000 * Cb + 102400320179, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW : ((n : ℝ) + 1) ^ ((31 : ℝ) / 16) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hZ31 := pf31_Z_pow n 31
  have hZ16 := pf31_Z_pow n 16
  have hD := pf31_delta_le_two_Z n
  have hb := hCb n
  have hPn : (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤ (bfsSteps74 1 n : ℝ) := by
    have : n * Nat.clog 2 (n + 2) ≤ bfsSteps74 1 n := by
      unfold bfsSteps74
      nlinarith [Nat.zero_le (n * Nat.clog 2 (n + 2)), Nat.zero_le (Nat.clog 2 (n + 2))]
    exact_mod_cast this
  unfold pr31SmallSteps
  generalize 24 * n * Nat.clog 2 (n + 2) / p31Delta n = B at hb ⊢
  push_cast
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hBn : (B : ℝ) * n * (Nat.clog 2 (n + 2) : ℝ) ≤ Cb * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    calc (B : ℝ) * n * (Nat.clog 2 (n + 2) : ℝ) = (B : ℝ) * ((n : ℝ) * Nat.clog 2 (n + 2)) := by
          ring
      _ ≤ (B : ℝ) * (bfsSteps74 1 n : ℝ) := mul_le_mul_of_nonneg_left hPn hB0
      _ ≤ _ := hb
  have hZ1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) :=
    Real.one_le_rpow x1 (by norm_num)
  generalize ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) = Z at hZ31 hZ16 hD hZ1
  have hk16 : ((16 : ℕ) : ℝ) / 16 = 1 := by norm_num
  rw [hk16, Real.rpow_one] at hZ16
  have hk31 : ((31 : ℕ) : ℝ) / 16 = (31 : ℝ) / 16 := by norm_num
  rw [hk31] at hZ31
  rw [← hZ31] at hW
  generalize ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) = W at hW hBn ⊢
  have hZ0 : 0 ≤ Z := by linarith
  have hDn0 : (0 : ℝ) ≤ (p31Delta n : ℝ) := Nat.cast_nonneg _
  have hnZ : (n : ℝ) ≤ Z ^ 16 := by linarith
  have Z31 : 1 ≤ Z ^ 31 := one_le_pow₀ hZ1
  have t1 : (p31Delta n : ℝ) ^ 4 * n ≤ 16 * Z ^ 31 :=
    calc (p31Delta n : ℝ) ^ 4 * n ≤ (2 * Z) ^ 4 * Z ^ 16 :=
          mul_le_mul (pow_le_pow_left₀ hDn0 hD 4) hnZ n0 (by positivity)
      _ = 16 * Z ^ 20 := by ring
      _ ≤ 16 * Z ^ 31 := by
          have := pow_le_pow_right₀ hZ1 (by norm_num : 20 ≤ 31)
          linarith
  have t2 : (p31Delta n : ℝ) ^ 14 * n ≤ 16384 * Z ^ 31 :=
    calc (p31Delta n : ℝ) ^ 14 * n ≤ (2 * Z) ^ 14 * Z ^ 16 :=
          mul_le_mul (pow_le_pow_left₀ hDn0 hD 14) hnZ n0 (by positivity)
      _ = 16384 * Z ^ 30 := by ring
      _ ≤ 16384 * Z ^ 31 := by
          have := pow_le_pow_right₀ hZ1 (by norm_num : 30 ≤ 31)
          linarith
  have t3 : (n : ℝ) ≤ Z ^ 31 := hnZ.trans (pow_le_pow_right₀ hZ1 (by norm_num))
  have W1 : Z ^ 31 ≤ W := hW
  linarith

public theorem prefixSteps31_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixSteps31 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨Cp, hCp⟩ := produceSteps31_asymptotic hε
  have Cp0 : 0 ≤ Cp := by
    have h0 := hCp 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  obtain ⟨Cs, Cs0, hCs⟩ := pr31SmallSteps_asymptotic hε
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 : 0 ≤ cL := by
    have h0 := hcL 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  refine ⟨Cp + Cs + 11000 * cL + 663, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hWn : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le x1 (by linarith : (1 : ℝ) ≤ (31 : ℝ) / 16 + ε)
    rwa [Real.rpow_one] at this
  have hWZ : ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hD := pf31_delta_le_two_Z n
  have hsetup : (setup74Steps n : ℝ) ≤ 425 * ((n : ℝ) + 1) := by
    exact_mod_cast setup74Steps_le n
  have hgeom : (geomSteps74 n : ℝ) ≤ 11000 * (bfsSteps74 1 n : ℝ) := by
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    exact_mod_cast g
  have hP := hcL n
  have hprod := hCp n
  have hsmall := hCs n
  have hpatch : (patchSteps31 n : ℝ) = 45 * (p31Delta n : ℝ) + 121 := by
    unfold patchSteps31; push_cast; ring
  unfold prefixSteps31
  push_cast
  rw [hpatch]
  generalize ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) = W at hW1 hWn hWZ hprod hsmall ⊢
  have W1 : 1 ≤ W := x1.trans hWn
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * W := hP.trans (mul_le_mul_of_nonneg_left hW1 cL0)
  nlinarith

public theorem lateEarlySteps31_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps31 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 : 0 ≤ cL := by
    have h0 := hcL 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  refine ⟨140000 * cL + 211, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hWZ : ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hW0 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.one_le_rpow x1 (by linarith)
  have hD := pf31_delta_le_two_Z n
  have hnat : lateEarlySteps31 n = lateEarlySteps74 n + patchSteps31 n := by
    unfold lateEarlySteps31 lateEarlySteps74
    omega
  have hle : (lateEarlySteps74 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps74_le n
  have hpatch : (patchSteps31 n : ℝ) = 45 * (p31Delta n : ℝ) + 121 := by
    unfold patchSteps31; push_cast; ring
  have hP := hcL n
  rw [hnat]
  push_cast
  rw [hpatch]
  generalize ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) = W at hW1 hWZ hW0 ⊢
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * W := hP.trans (mul_le_mul_of_nonneg_left hW1 cL0)
  nlinarith

#print axioms Main31At.ofPr31
#print axioms Main31At.sampler
#print axioms main31_flag_of_threshold
#print axioms early31_iff_of_main
#print axioms SetupDir31.of_same
#print axioms main31Dict_run
#print axioms main31Geom_run
#print axioms main31Prefix_run
#print axioms main31Prefix_cases
#print axioms main31_early
#print axioms main31_mainPath
#print axioms main31_mainPath_expected
#print axioms main31_cases
#print axioms main31Prefix_early_main
#print axioms main31_expected_early_main
#print axioms pf31_delta_le_two_Z
#print axioms pf31_bdP_asymptotic
#print axioms pr31SmallSteps_asymptotic
#print axioms prefixSteps31_asymptotic
#print axioms lateEarlySteps31_asymptotic

end ImproveAudit
