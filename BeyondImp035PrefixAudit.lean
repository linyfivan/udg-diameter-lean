module

public import BeyondImp035ParamAudit
public import BeyondImp035SmallCostAudit
public import BeyondImp035NPCatalogueAudit
public import BeyondImp034PrefixAudit
import all BeyondImp034PrefixAudit
import all RealRam
import all BaselineTarget

set_option autoImplicit false

namespace BeyondImp035Prefix

open BaselineAudit ImproveAudit BeyondImp035Param UDG UDG.Ram UDG.Spec MeasureTheory
open BeyondImp035Partition BeyondImp035Small BeyondImp035SmallCost BeyondImp034Prefix
open scoped ENNReal

section Produce

@[expose] public def produceSteps35 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n)

public theorem produceSteps35_eq (n : ℕ) :
    produceSteps35 n = produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n) := rfl

public theorem produce74_spec35_steps {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir35 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p35Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p35Delta n)) L ∧
      BfsReady74 (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p35Delta n)).point m' ∧
      L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps35 n :=
  produce74_spec35 point setup input ready main conn

end Produce

section Body

@[expose] public def pr35SmallPattern (n : ℕ) : ℕ := 625 * p35Delta n ^ 9 * n

@[expose] public def pr35SmallTotal (n B : ℕ) : ℕ :=
  10000 * (2 * p35Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) + pr35SmallPattern n) +
    108 * n + 115

@[expose] public def pr35SmallSteps (n : ℕ) : ℕ := pr35SmallStepsOf (p35Delta n) n

public theorem pr35SmallTotal_eq (n B : ℕ) :
    pr35SmallTotal n B = 10000 * (2 * p35Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) +
      625 * p35Delta n ^ 9 * n) + 108 * n + 115 := rfl

public theorem pf35_small_total_le {n B : ℕ} (main : smallFlag74 n (p35Delta n) = 0)
    (hB : B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    pr35SmallTotal n B ≤ pr35SmallSteps n := by
  have hΔpos : 0 < p35Delta n := by have := p35t_main_delta_ge main; omega
  exact pf35_small_cost_le hΔpos (p35t_main_pow_ten_le main) hB

public theorem pr35SmallPattern_le_total (n B : ℕ) :
    10000 * pr35SmallPattern n ≤ pr35SmallTotal n B := by
  unfold pr35SmallTotal
  generalize pr35SmallPattern n = P
  generalize 2 * p35Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) = Q
  rw [Nat.mul_add]
  omega

public theorem small35_spec_main {n : ℕ} {point : Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (main : smallFlag74 n (p35Delta n) = 0)
    (h : Static74 m (main35Ctx point L) L) (rdy : BfsReady74 (main35Ctx point L).point m)
    (hB : L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2))
    (c208 : Holds m dir74Ans (main35Ctx point L).E) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max (main35Ctx point L).E
        (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ)) ∧
      Static74 m' (main35Ctx point L) L ∧ BfsReady74 (main35Ctx point L).point m' ∧
      FrameOn (smW n) m m' ∧ c ≤ pr35SmallTotal n L.B ∧ c ≤ pr35SmallSteps n :=
  MemSpec.mono (small35_spec_E h rdy (p35Delta_le_self n) c208) fun _ _ ⟨a, s, r, f, k⟩ ↦
    have kt : _ ≤ pr35SmallTotal n L.B := k.trans (small35_cost_le h)
    ⟨a, s, r, f, kt, kt.trans (pf35_small_total_le main hB)⟩

public structure Main35At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p35Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main35Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main35Ctx point L))
  static : Static74 σ0.memory (main35Ctx point L) L
  ready : BfsReady74 (main35Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main35Ctx point L).E (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ))
  boundary : L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2)
  extra : Dir31Extra σ0.memory n

public theorem Main35At.rho_cell {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main35At point σ0 L) :
    Holds σ0.memory dir74Rho (p35Rho n) ∧ (main35Ctx point L).Δ ^ 2 = p35Rho n := by
  have e := p35t_main_rho_eq M.main
  refine ⟨?_, e.symm⟩
  rw [e]
  exact M.static.dirs.rho

public theorem Main35At.sampler {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main35At point σ0 L) :
    0 < n ∧ (main35Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main35Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main35Ctx point L) ≤ regionBase n .staticData := by
  have le : (main35Ctx point L).Δ ^ 2 ≤ n := p35t_main_sq_le M.main
  exact ⟨p35t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem pr35Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p35Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main35Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main35Body σ c k (.normal σ0 c) ∧ Main35At point σ0 L ∧
        k ≤ produceSteps35 n + pr35SmallSteps n + 16) := by
  have hn : 0 < n := p35t_main_pos main
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
    have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
      produce74_spec35_steps point setup.toSetupDir35 input ready main conn tape c σ hσ
    have extra5 : Dir31Extra σ5.memory n := Dir31Extra.of_frameOn (W := Produce74Frame n)
      setup.extra f5 (fun i l u ↦ by
      unfold Produce74Frame segBase; omega) f221
    have static5' : Static74 σ5.memory (main35Ctx point L) L := static5
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
    have extra6 : Dir31Extra σ6.memory n := extra5.of_same (lo := 211) (hi := 221)
      (fun i hi l u ↦ by
        rw [m6]
        exact cellUpdate_other _ _ hi (by unfold dir74Ans; omega) (by unfold dir74Ans; omega))
      le_rfl le_rfl f221
    have static6 : Static74 σ6.memory (main35Ctx point L) L := by
      rw [m6]; exact static5'.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main35Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main35Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    have hΔpos : 0 < p35Delta n := by have := p35t_main_delta_ge main; omega
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
      small35_spec_steps static6 ready6 (p35Delta_le_self n) hΔpos (p35t_main_pow_ten_le main)
        hB ans6 tape c σ6 rfl
    have extra7 : Dir31Extra σ7.memory n := Dir31Extra.of_frameOn (W := smW n) extra6 f7
      (fun i l u ↦ by
      unfold smW segBase; omega) f221
    have cost7 : k7 ≤ pr35SmallSteps n := hk7
    obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main35Ctx point L).Δ ^ 2)
      (table74Len (main35Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB, extra8⟩, ?_⟩
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p35Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main35Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

end Body

section Program

@[expose] public def main35Prefix : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr35Patch 128) (iteCell dir74N main74Zero main35Geom))))

@[expose] public def main35 (cont : Stmt) : Stmt :=
  .seq main35Prefix (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def setupSteps35 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + setup31ExtraSteps n + pr35PatchSteps n

@[expose] public def prefixSteps35 (n : ℕ) : ℕ :=
  setupSteps35 n + geomSteps74 n + produceSteps35 n + pr35SmallSteps n + 27

@[expose] public def earlySteps35 (n : ℕ) : ℕ :=
  setupSteps35 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def lateEarlySteps35 (n : ℕ) : ℕ :=
  setupSteps35 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early35 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p35Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

public theorem main35_flag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p35Delta n) = 0 :=
  p35t_smallFlag_of_threshold (p35tN0_le_p31tN0.trans hn)

public theorem small35_lt_threshold {n : ℕ} (h : smallFlag74 n (p35Delta n) ≠ 0) :
    n < p31tN0 := by
  by_contra hc
  exact h (main35_flag_of_threshold (not_lt.mp hc))

public theorem small35_lt_p35tN0 {n : ℕ} (h : smallFlag74 n (p35Delta n) ≠ 0) :
    n < p35tN0 := by
  by_contra hc
  exact h (p35t_smallFlag_of_threshold (not_lt.mp hc))

public theorem early35_iff_of_main {n : ℕ} (point : Input n)
    (main : smallFlag74 n (p35Delta n) = 0) :
    Early35 point ↔ (¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
      ¬ (UDG.Spec.unitDiskGraph point).Connected) := by
  have h2 := p35t_main_two_le main
  constructor
  · rintro (h | h | h | h)
    · omega
    · exact Or.inl h
    · exact absurd main h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

public theorem setupSteps35_le (n : ℕ) : setupSteps35 n ≤ 1471 * (n + 1) := by
  have h1 := setup74Steps_le n
  have h2 := p31Delta_le_self n
  have h3 := setup31ExtraSteps_le n
  have h4 := pr35PatchSteps_le n
  unfold setupSteps35 patchSteps31
  omega

end Program

section Helpers

private theorem pf35_setupDir35X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir35X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir35X m' n := by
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

private theorem pf35_setupStages {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k σq, (∀ {k' : ℕ} {out : Outcome (wordWidth 96 n)},
        Exec tape (iteCell dir74N main74Zero main35Geom) σq 0 k' out →
        Exec tape main35Prefix initial.store 0 (k + k') out) ∧
      SetupDir35X σq.memory n ∧
      InputAt σq.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k ≤ setupSteps35 n := by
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
  obtain ⟨kq, σq, eq, setupQ, extraQ, frameQ, hkq⟩ :=
    pr35Patch_spec_X (C := 128) (by norm_num) setupX tape 0 σx rfl
  refine ⟨k1 + (kp + (kx + kq)), σq, fun {k' out} h ↦ ?_, ⟨setupQ, extraQ⟩,
    pf34_inputAt_of_patch (pf34_inputAt_of_extra (pf34_inputAt_of_patch input1 frameP) frameX)
      frameQ, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (Exec.seqNormal eq h)))
    rw [show k1 + (kp + (kx + (kq + k'))) = k1 + (kp + (kx + kq)) + k' by omega] at run
    exact run
  · unfold setupSteps35 patchSteps31
    omega

private theorem pf35_not_early {n : ℕ} {point : Input n} (ne : ¬ Early35 point) :
    0 < n ∧ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∧ smallFlag74 n (p35Delta n) = 0 ∧
      (UDG.Spec.unitDiskGraph point).Connected := by
  simp only [Early35, not_or, not_not] at ne
  obtain ⟨h0, ok, main, conn⟩ := ne
  exact ⟨Nat.pos_of_ne_zero h0, ok, main, conn⟩

end Helpers

section Tail

public theorem main35Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early35 point ∧
      ∃ k, Exec tape main35Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early35 point ∧ ∃ k σ0 L, Exec tape main35Dict σ c k (.normal σ0 c) ∧
        Main35At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps35 n + pr35SmallSteps n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir35X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p35Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main35Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p35Delta n) = 0
  · rcases pr35Body_run point m4 setup3 input3 ready3 main tape c with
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
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p35Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main35Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early35 point ∧
      ∃ k, Exec tape main35Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early35 point ∧ ∃ k σ0 L, Exec tape main35Geom σ c k (.normal σ0 c) ∧
        Main35At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps35 n + pr35SmallSteps n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf35_setupDir35X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main35Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main35Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
      unfold geomSteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
      unfold geomSteps74
      omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main35Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine Or.inl ⟨Or.inr (Or.inl ok), _, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

end Tail

section Prefix

public theorem main35Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early35 point ∧
      ∃ k, Exec tape main35Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ k σ0 L, Exec tape main35Prefix initial.store 0 k (.normal σ0 0) ∧
        Main35At point σ0 L ∧ k ≤ prefixSteps35 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf35_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main35Geom) tape 0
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
    unfold earlySteps35
    omega
  · rcases main35Geom_run point m2 hn setupQ inputQ tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, glue (nz2 (by omega) e), ?_⟩
      unfold earlySteps35
      omega
    · refine Or.inr ⟨ne, _, σ0, L, glue (nz2 (by omega) e), M, ?_⟩
      unfold prefixSteps35
      omega

public theorem main35Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early35 point ∧ ∀ tape, ∃ k, Exec tape main35Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main35At point σ0 L ∧ k0 ≤ prefixSteps35 n) := by
  by_cases early : Early35 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main35Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main35Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main35_early {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main35Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main35 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main35 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main35 cont).toProgram 96 point tape) ∧
      expectedSteps (main35 cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main35 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main35 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main35_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main35At point σ0 L)
    (C : (Fin (table74Len (main35Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main35Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main35 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main35 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main35 cont).toProgram 96 point tape) ∧
      expectedSteps (main35 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main35Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
            (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main35Prefix (main35 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main35_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main35At point σ0 L)
    (C : (Fin (table74Len (main35Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main35Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main35 cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main35Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main35Ctx point L)) → Bool,
          (∏ j, bernProb n ((main35Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 main35Prefix (main35 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C continues
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main35_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early35 point ∧
      (∀ tape steps, observe (main35 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main35 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main35 cont).toProgram 96 point tape) ∧
      expectedSteps (main35 cont).toProgram 96 n point ≤ earlySteps35 n) ∨
    (¬ Early35 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main35Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main35At point σ0 L ∧ k0 ≤ prefixSteps35 n) := by
  rcases main35Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main35_early cont point init runs⟩
  · exact Or.inr h

end Prefix

section EarlyMain

private theorem pf35Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p35Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main35Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir35X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main35Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr35Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf35Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p35Delta n) = 0) (early : Early35 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main35Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf35_setupDir35X_of_geomKeys setup frame2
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
      (x := main35Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      pf35Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main35Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main35Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p35Delta n) = 0) (early : Early35 point) (tape : BitTape) :
    ∃ k, Exec tape main35Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps35 n := by
  have hn : 0 < n := p35t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf35_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main35Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  obtain ⟨k, e, hk⟩ := pf35Geom_early_main point m2 hn setupQ inputQ main early tape 0
  refine ⟨_, glue (nz2 (by omega) e), ?_⟩
  unfold lateEarlySteps35
  omega

public theorem main35_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p35Delta n) = 0) (early : Early35 point) :
    expectedSteps (main35 cont).toProgram 96 n point ≤ lateEarlySteps35 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main35_early cont point init fun tape ↦
    main35Prefix_early_main point init main early tape).2.2.2

end EarlyMain

section Asymptotics

public theorem pf35_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p35Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) ≤ 2 * (p35Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p35Delta n) ^ 12 := by
    have h1 := le_p35Delta_pow n
    have h2 : 1 ≤ p35Delta n ^ 12 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 12 = 4096 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p35Delta n : ℝ)) ^ (12 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p35Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 12)
      ≤ ((2 * (p35Delta n : ℝ)) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p35Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pf35_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p35Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p35Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p35Delta n * p35Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) * (p35Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pf35_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) * (2 * (p35Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) * (p35Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem pf35_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 := pf34_const_nonneg hC
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pf35_bdCount_rpow_le n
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
      ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 12)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem produceSteps35_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (produceSteps35 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 hε
  have C0 := pf34_const_nonneg hC
  obtain ⟨Cb, Cb0, hCb⟩ := pf35_bdP_asymptotic hε
  refine ⟨140000 * C + 254604 * Cb, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p35Delta n)
  have hreal : (produceSteps35 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p35Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps35
    exact_mod_cast hnat
  have hexp : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hlin : (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    (hC n).trans (mul_le_mul_of_nonneg_left hexp C0)
  have hb := hCb n
  calc (produceSteps35 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε)) +
        254604 * (Cb * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε)) := by linarith
    _ = (140000 * C + 254604 * Cb) * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by ring

public theorem pf35_delta_le_two_Z (n : ℕ) :
    (p35Delta n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) := by
  have h1 := p35Delta_lt_Y_add_one n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 12) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow n0 (by linarith) (by norm_num)
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 12) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  linarith

public theorem pr35SmallSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (pr35SmallSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  obtain ⟨Cb, Cb0, hCb⟩ := pf35_bdP_asymptotic hε
  refine ⟨6280000 * Cb + 223, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  rw [Real.rpow_one] at hW
  have hb := hCb n
  unfold pr35SmallSteps pr35SmallStepsOf
  generalize 24 * n * Nat.clog 2 (n + 2) / p35Delta n = B at hb ⊢
  generalize bfsSteps74 1 n = P at hb ⊢
  generalize ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) = W at hW hb ⊢
  push_cast
  linarith

public theorem pr35SmallPattern_asymptotic (n : ℕ) :
    (pr35SmallPattern n : ℝ) ≤ 320000 * ((n : ℝ) + 1) ^ ((21 : ℝ) / 12) := by
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have d0 : (0 : ℝ) ≤ (p35Delta n : ℝ) := Nat.cast_nonneg _
  have h9 : (p35Delta n : ℝ) ^ 9 ≤ (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12)) ^ 9 :=
    pow_le_pow_left₀ d0 (pf35_delta_le_two_Z n) 9
  have hz : (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 12)) ^ 9 =
      512 * ((n : ℝ) + 1) ^ ((9 : ℝ) / 12) := by
    rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ ((1 : ℝ) / 12)) 9,
      ← Real.rpow_mul x0.le]
    norm_num
  have hs : ((n : ℝ) + 1) ^ ((21 : ℝ) / 12) = ((n : ℝ) + 1) ^ ((9 : ℝ) / 12) * ((n : ℝ) + 1) := by
    rw [show (21 : ℝ) / 12 = 9 / 12 + 1 by norm_num, Real.rpow_add x0, Real.rpow_one]
  have h9' := h9.trans hz.le
  have n1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  unfold pr35SmallPattern
  push_cast
  calc 625 * (p35Delta n : ℝ) ^ 9 * (n : ℝ)
      ≤ 625 * (512 * ((n : ℝ) + 1) ^ ((9 : ℝ) / 12)) * ((n : ℝ) + 1) := by gcongr
    _ = 320000 * ((n : ℝ) + 1) ^ ((21 : ℝ) / 12) := by rw [hs]; ring

public theorem prefixSteps35_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixSteps35 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  obtain ⟨Cp, Cp0, hCp⟩ := produceSteps35_asymptotic hε
  obtain ⟨Cs, Cs0, hCs⟩ := pr35SmallSteps_asymptotic hε
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨Cp + Cs + 12498 * cL, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : setupSteps35 n + geomSteps74 n + 27 ≤ 12498 * bfsSteps74 1 n := by
    have s := setupSteps35_le n
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    have p := pf34_succ_le_bfs n
    omega
  have hreal : ((setupSteps35 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤ 12498 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast hnat
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  have hprod := hCp n
  have hsmall := hCs n
  have e : (prefixSteps35 n : ℝ) = ((setupSteps35 n + geomSteps74 n + 27 : ℕ) : ℝ) +
      (produceSteps35 n : ℝ) + (pr35SmallSteps n : ℝ) := by
    unfold prefixSteps35; push_cast; ring
  rw [e]
  linarith

public theorem lateEarlySteps35_le (n : ℕ) : lateEarlySteps35 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := setupSteps35_le n
  have p := pf34_succ_le_bfs n
  have e : lateEarlySteps35 n + setup74Steps n = lateEarlySteps74 n + setupSteps35 n := by
    unfold lateEarlySteps35 lateEarlySteps74
    omega
  omega

public theorem lateEarlySteps35_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps35 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hle : (lateEarlySteps35 n : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps35_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  linarith

public theorem earlySteps35_small_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (p35Delta n) ≠ 0 →
      (earlySteps35 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by
  refine ⟨(((Finset.range p31tN0).sup earlySteps35 : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n h ↦ ?_⟩
  have hle : earlySteps35 n ≤ (Finset.range p31tN0).sup earlySteps35 :=
    Finset.le_sup (f := earlySteps35) (Finset.mem_range.mpr (small35_lt_threshold h))
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have W1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) :=
    Real.one_le_rpow x1 (by positivity)
  calc (earlySteps35 n : ℝ) ≤ (((Finset.range p31tN0).sup earlySteps35 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) W1

public theorem main35_expected_early_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cont : Stmt) (n : ℕ) (point : Input n), Early35 point →
      expectedSteps (main35 cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε)) := by
  obtain ⟨C1, C10, h1⟩ := lateEarlySteps35_asymptotic hε
  obtain ⟨C2, C20, h2⟩ := earlySteps35_small_asymptotic hε
  refine ⟨C1 + C2, by linarith, fun cont n point early ↦ ?_⟩
  have W0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ C1 + C2 →
      ENNReal.ofReal (a * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε)) ≤
        ENNReal.ofReal ((C1 + C2) * ((n : ℝ) + 1) ^ ((23 : ℝ) / 12 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha W0)
  by_cases main : smallFlag74 n (p35Delta n) = 0
  · refine (main35_expected_early_main cont point main early).trans ?_
    refine le_trans ?_ (mono C1 (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  · obtain ⟨initial, init⟩ := initialState_some74 point
    rcases main35_cases cont point init with ⟨-, -, -, -, hE⟩ | ⟨ne, -⟩
    · refine hE.trans (le_trans ?_ (mono C2 (by linarith)))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h2 n main)
    · exact absurd early ne

end Asymptotics

end BeyondImp035Prefix

#print axioms BeyondImp035Prefix.produceSteps35_eq
#print axioms BeyondImp035Prefix.produce74_spec35_steps
#print axioms BeyondImp035Prefix.pr35SmallTotal_eq
#print axioms BeyondImp035Prefix.pf35_small_total_le
#print axioms BeyondImp035Prefix.pr35SmallPattern_le_total
#print axioms BeyondImp035Prefix.small35_spec_main
#print axioms BeyondImp035Prefix.Main35At.rho_cell
#print axioms BeyondImp035Prefix.Main35At.sampler
#print axioms BeyondImp035Prefix.pr35Body_run
#print axioms BeyondImp035Prefix.main35_flag_of_threshold
#print axioms BeyondImp035Prefix.small35_lt_threshold
#print axioms BeyondImp035Prefix.small35_lt_p35tN0
#print axioms BeyondImp035Prefix.early35_iff_of_main
#print axioms BeyondImp035Prefix.setupSteps35_le
#print axioms BeyondImp035Prefix.main35Dict_run
#print axioms BeyondImp035Prefix.main35Geom_run
#print axioms BeyondImp035Prefix.main35Prefix_run
#print axioms BeyondImp035Prefix.main35Prefix_cases
#print axioms BeyondImp035Prefix.main35_early
#print axioms BeyondImp035Prefix.main35_mainPath
#print axioms BeyondImp035Prefix.main35_mainPath_expected
#print axioms BeyondImp035Prefix.main35_cases
#print axioms BeyondImp035Prefix.main35Prefix_early_main
#print axioms BeyondImp035Prefix.main35_expected_early_main
#print axioms BeyondImp035Prefix.pf35_succ_rpow_le_two_mul_delta
#print axioms BeyondImp035Prefix.pf35_bdCount_rpow_le
#print axioms BeyondImp035Prefix.pf35_bdP_asymptotic
#print axioms BeyondImp035Prefix.produceSteps35_asymptotic
#print axioms BeyondImp035Prefix.pf35_delta_le_two_Z
#print axioms BeyondImp035Prefix.pr35SmallSteps_asymptotic
#print axioms BeyondImp035Prefix.pr35SmallPattern_asymptotic
#print axioms BeyondImp035Prefix.prefixSteps35_asymptotic
#print axioms BeyondImp035Prefix.lateEarlySteps35_le
#print axioms BeyondImp035Prefix.lateEarlySteps35_asymptotic
#print axioms BeyondImp035Prefix.earlySteps35_small_asymptotic
#print axioms BeyondImp035Prefix.main35_expected_early_asymptotic
