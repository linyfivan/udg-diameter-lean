module

public import BeyondImp037SmallAudit
public import BeyondImp037TotalAudit
public import BeyondImp036PrefixAudit
public import BeyondImp037NPSmallSafeAudit
public import BeyondImp035NPTopAudit
import all BeyondImp034PrefixAudit
import all RealRam
import all BaselineTarget

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Prefix

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp036Param BeyondImp037Param UDG
  UDG.Ram UDG.Spec MeasureTheory
open BeyondImp035Partition BeyondImp035Small BeyondImp035SmallCost BeyondImp034Prefix
  BeyondImp035Prefix BeyondImp037SmPiece BeyondImp037SmallBridge BeyondImp037Small
  BeyondImp037Ledger BeyondImp037Total
open scoped ENNReal

section Program

@[expose] public def patchWith (C a b : ℕ) : Stmt :=
  .seq (.seq (storeConstCell 0 C)
    (.seq (.seq (mulCells (C + 1) C C) (.seq (mulCells (C + 2) (C + 1) (C + 1))
      (.seq (mulCells (C + 3) (C + 2) a) (.seq (mulCells (C + 4) (C + 3) b)
        (wordOpCells .lt (C + 5) (C + 4) dir74N)))))
    (.seq (whileCell (C + 5) (.seq (addConstCell C C 1)
      (.seq (mulCells (C + 1) C C) (.seq (mulCells (C + 2) (C + 1) (C + 1))
        (.seq (mulCells (C + 3) (C + 2) a) (.seq (mulCells (C + 4) (C + 3) b)
          (wordOpCells .lt (C + 5) (C + 4) dir74N)))))))
    (.seq (copyWordCell C dir74Delta)
    (.seq (mulCells (C + 6) C C)
    (.seq (wordOpCells .lt (C + 7) dir74N (C + 6))
    (.seq (iteCell (C + 7) (copyWordCell (C + 6) dir74Rho) (copyWordCell dir74N dir74Rho))
      (copyWordCell dir74Rho dir74A))))))))
    (.seq (setup74Bits C) (smallFlag74Program C))

public theorem pr37Patch_eq_patchWith (C : ℕ) :
    pr37Patch C = patchWith C (C + 2) C ∧ pr36Patch C = patchWith C C (C + 3) :=
  ⟨rfl, rfl⟩

@[expose] public def prefixWith (patch sm : Stmt) : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq patch (iteCell dir74N main74Zero
        (.seq (geomKeys74 128) (iteCell dir74Disc
          (.seq (geomDictProg74 128) (iteCell dir74Small
            (.seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq sm sampler74Prologue)))
            (allPairs74 bfs74)))
          .retInf))))))

@[expose] public def main37Body : Stmt :=
  .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small37 sampler74Prologue))

@[expose] public def main37Dict : Stmt :=
  .seq (geomDictProg74 128) (iteCell dir74Small main37Body (allPairs74 bfs74))

@[expose] public def main37Geom : Stmt :=
  .seq (geomKeys74 128) (iteCell dir74Disc main37Dict .retInf)

@[expose] public def main37Prefix : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr37Patch 128) (iteCell dir74N main74Zero main37Geom))))

@[expose] public def main37 (cont : Stmt) : Stmt :=
  .seq main37Prefix (.seq (bernFamilyProgram low74Sampler) cont)

public theorem main37Prefix_eq :
    main37Prefix = prefixWith (pr37Patch 128) small37 ∧
      BeyondImp036Prefix.main36Prefix = prefixWith (pr36Patch 128) small35 :=
  ⟨rfl, rfl⟩

public theorem main37Body_eq :
    main37Body =
      .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small37 sampler74Prologue)) ∧
    main35Body =
      .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small35 sampler74Prologue)) :=
  ⟨rfl, rfl⟩

public theorem main37_eq (cont : Stmt) :
    main37 cont = .seq main37Prefix (.seq (bernFamilyProgram low74Sampler) cont) ∧
      BeyondImp036Prefix.main36 cont =
        .seq BeyondImp036Prefix.main36Prefix (.seq (bernFamilyProgram low74Sampler) cont) :=
  ⟨rfl, rfl⟩

end Program

section Produce

public theorem setupDir37_of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir37 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir37 m' n := by
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, -⟩ := p74_layout n
  have off : ∀ a, 192 ≤ a → a < 256 → (a < 201 ∨ 208 ≤ a) → ¬ Produce74Frame n a := by
    intro a h1 h2 h3
    unfold Produce74Frame
    omega
  have rd : ∀ a v, 192 ≤ a → a < 256 → (a < 201 ∨ 208 ≤ a) → Holds m a v → Holds m' a v :=
    fun a v h1 h2 h3 hv ↦ ldHolds_of_frame f hv (by omega) (off a h1 h2 h3)
  exact ⟨tbDir74_of_frame h.dir f (by omega) fun i hi ↦ off i (by omega) (by omega) (by omega),
    rd _ _ (by decide) (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) (by decide) h.rho,
    rd _ _ (by decide) (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) (by decide) h.bits,
    rd _ _ (by decide) (by decide) (by decide) h.small⟩

public theorem produce74_spec37 {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir37 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p37Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main37Ctx point L) L ∧
      BfsReady74 (main37Ctx point L).point m' ∧
      L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps37 n := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := p37t_main_pos main
  have hΔ := p37t_main_clog_le main
  have hΔn := p37Delta_le_self n
  have hΔpos : 0 < p37Delta n := by have := p37t_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p37Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setupDir37_of_produceFrame setup f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p37Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setupDir37_of_produceFrame setup₁ f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p37Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p37Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p37Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p37Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceSteps37 produceBound74 at *
  omega

public theorem produceSteps37_eq (n : ℕ) :
    produceSteps37 n = produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p37Delta n) := rfl

end Produce

section Body

public structure Main37At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p37Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main37Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main37Ctx point L))
  static : Static74 σ0.memory (main37Ctx point L) L
  ready : BfsReady74 (main37Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
  boundary : L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2)
  extra : Dir31Extra σ0.memory n

public theorem Main37At.rho_cell {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    Holds σ0.memory dir74Rho (p37Rho n) ∧ (main37Ctx point L).Δ ^ 2 = p37Rho n := by
  have e := p37t_main_rho_eq M.main
  refine ⟨?_, e.symm⟩
  rw [e]
  exact M.static.dirs.rho

public theorem Main37At.sampler {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    0 < n ∧ (main37Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main37Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main37Ctx point L) ≤ regionBase n .staticData := by
  have le : (main37Ctx point L).Δ ^ 2 ≤ n := p37t_main_sq_le M.main
  exact ⟨p37t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem Main37At.driver {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    32 ≤ n ∧ (main37Ctx point L).Δ ^ 2 ≤ n ∧ 25 ≤ (main37Ctx point L).Δ ∧
      24 * Nat.clog 2 (n + 2) < (main37Ctx point L).Δ := by
  have h := p37t_main_n_gt_pow M.main
  have : (32 : ℕ) ≤ 24 ^ 9 := by norm_num
  exact ⟨by omega, p37t_main_sq_le M.main, p37t_main_delta_ge M.main, p37t_main_clog_lt M.main⟩

public theorem Main37At.ans_le {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ)
        ≤ n ∧
      max (main37Ctx point L).E
          (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ) <
        2 ^ wordWidth 96 n := by
  have h := (main35_ans_le M.static).1
  have fit := segments_fit n
  have low := low_le_seg n
  exact ⟨h, by omega⟩

public theorem pr37Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p37Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main37Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main37Body σ c k (.normal σ0 c) ∧ Main37At point σ0 L ∧
        k ≤ produceSteps37 n + pr37SmallStepsOf cSm37 (p37Delta n) n + 16) := by
  have hn : 0 < n := p37t_main_pos main
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
    have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
      produce74_spec37 point setup.toSetupDir37 input ready main conn tape c σ hσ
    have extra5 : Dir31Extra σ5.memory n := Dir31Extra.of_frameOn (W := Produce74Frame n)
      setup.extra f5 (fun i l u ↦ by
      unfold Produce74Frame segBase; omega) f221
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5.dirs.E
    have extra6 : Dir31Extra σ6.memory n := extra5.of_same (lo := 211) (hi := 221)
      (fun i hi l u ↦ by
        rw [m6]
        exact cellUpdate_other _ _ hi (by unfold dir74Ans; omega) (by unfold dir74Ans; omega))
      le_rfl le_rfl f221
    have static6 : Static74 σ6.memory (main37Ctx point L) L := by
      rw [m6]; exact static5.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main37Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main37Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
      small37_spec_main static6 ready6 main rfl hB ans6 tape c σ6 rfl
    have extra7 : Dir31Extra σ7.memory n := small37_extra extra6 f7
    obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main37Ctx point L).Δ ^ 2)
      (table74Len (main37Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB, extra8⟩, ?_⟩
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p37Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main37Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

end Body

section Bounds

@[expose] public def prefixSteps37 (n : ℕ) : ℕ :=
  prefixShape37 (pr37SmallStepsOf cSm37 (p37Delta n) n) n

public theorem prefixSteps37_eq (n : ℕ) :
    prefixSteps37 n = setupSteps37 n + geomSteps74 n + produceSteps37 n +
      pr37SmallStepsOf cSm37 (p37Delta n) n + 27 := rfl

@[expose] public def earlySteps37 (n : ℕ) : ℕ :=
  setupSteps37 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early37 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p37Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

public theorem main37_flag_of_threshold {n : ℕ} (hn : p37tN0 ≤ n) :
    smallFlag74 n (p37Delta n) = 0 :=
  p37t_smallFlag_of_threshold hn

public theorem small37_le_exact {n : ℕ} (h : smallFlag74 n (p37Delta n) ≠ 0) : n ≤ 2448 ^ 9 := by
  by_contra hc
  exact h (p37t_main_iff.mpr (not_le.mp hc))

public theorem small37_lt_p37tN0 {n : ℕ} (h : smallFlag74 n (p37Delta n) ≠ 0) : n < p37tN0 :=
  lt_of_le_of_lt (small37_le_exact h) p37t_2448_pow_lt_p37tN0

public theorem main37_flag_disclosure :
    (∀ n : ℕ, smallFlag74 n (p37Delta n) = 0 ↔ 2448 ^ 9 < n) ∧
      smallFlag74 (2448 ^ 9) (p37Delta (2448 ^ 9)) = 1 ∧
      smallFlag74 (2448 ^ 9 + 1) (p37Delta (2448 ^ 9 + 1)) = 0 ∧
      p37tN0 = 2 ^ 120 ∧ 2448 ^ 9 < p37tN0 ∧
      (∀ n : ℕ, p37tN0 ≤ n → smallFlag74 n (p37Delta n) = 0) :=
  ⟨fun _ ↦ p37t_main_iff, p37t_smallFlag_2448_pow, p37t_smallFlag_2448_pow_succ, rfl,
    p37t_2448_pow_lt_p37tN0, fun _ h ↦ main37_flag_of_threshold h⟩

public theorem early37_iff_of_main {n : ℕ} (point : Input n)
    (main : smallFlag74 n (p37Delta n) = 0) :
    Early37 point ↔ (¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
      ¬ (UDG.Spec.unitDiskGraph point).Connected) := by
  have h2 := p37t_main_two_le main
  constructor
  · rintro (h | h | h | h)
    · omega
    · exact Or.inl h
    · exact absurd main h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

end Bounds

section Helpers

private theorem pf37_setupDir37X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir37X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir37X m' n := by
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

private theorem pf37_setupStages {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k σq, (∀ {k' : ℕ} {out : Outcome (wordWidth 96 n)},
        Exec tape (iteCell dir74N main74Zero main37Geom) σq 0 k' out →
        Exec tape main37Prefix initial.store 0 (k + k') out) ∧
      SetupDir37X σq.memory n ∧
      InputAt σq.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k ≤ setupSteps37 n := by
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
    pr37Patch_spec_X (C := 128) (by norm_num) setupX tape 0 σx rfl
  refine ⟨k1 + (kp + (kx + kq)), σq, fun {k' out} h ↦ ?_, ⟨setupQ, extraQ⟩,
    pf34_inputAt_of_patch (pf34_inputAt_of_extra (pf34_inputAt_of_patch input1 frameP) frameX)
      frameQ, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (Exec.seqNormal eq h)))
    rw [show k1 + (kp + (kx + (kq + k'))) = k1 + (kp + (kx + kq)) + k' by omega] at run
    exact run
  · unfold setupSteps37 patchSteps31
    omega

end Helpers

section Tail

public theorem main37Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early37 point ∧
      ∃ k, Exec tape main37Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early37 point ∧ ∃ k σ0 L, Exec tape main37Dict σ c k (.normal σ0 c) ∧
        Main37At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps37 n + pr37SmallStepsOf cSm37 (p37Delta n) n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir37X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p37Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main37Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p37Delta n) = 0
  · rcases pr37Body_run point m4 setup3 input3 ready3 main tape c with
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
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p37Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main37Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early37 point ∧
      ∃ k, Exec tape main37Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early37 point ∧ ∃ k σ0 L, Exec tape main37Geom σ c k (.normal σ0 c) ∧
        Main37At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps37 n + pr37SmallStepsOf cSm37 (p37Delta n) n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf37_setupDir37X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main37Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main37Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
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

public theorem main37Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early37 point ∧
      ∃ k, Exec tape main37Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ k σ0 L, Exec tape main37Prefix initial.store 0 k (.normal σ0 0) ∧
        Main37At point σ0 L ∧ k ≤ prefixSteps37 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf37_setupStages point init tape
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
    unfold earlySteps37
    omega
  · rcases main37Geom_run point m2 hn setupQ inputQ tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, glue (nz2 (by omega) e), ?_⟩
      unfold earlySteps37
      omega
    · refine Or.inr ⟨ne, _, σ0, L, glue (nz2 (by omega) e), M, ?_⟩
      rw [prefixSteps37_eq]
      omega

public theorem main37Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early37 point ∧ ∀ tape, ∃ k, Exec tape main37Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main37At point σ0 L ∧ k0 ≤ prefixSteps37 n) := by
  by_cases early : Early37 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main37Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main37Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main37_early {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main37Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main37 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main37 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main37 cont).toProgram 96 point tape) ∧
      expectedSteps (main37 cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main37 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main37 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main37_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main37At point σ0 L)
    (C : (Fin (table74Len (main37Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main37Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main37 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main37 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main37 cont).toProgram 96 point tape) ∧
      expectedSteps (main37 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main37Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
            (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main37Prefix (main37 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main37_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main37At point σ0 L)
    (C : (Fin (table74Len (main37Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main37Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main37 cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main37Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main37Ctx point L)) → Bool,
          (∏ j, bernProb n ((main37Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 main37Prefix (main37 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C continues
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main37_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early37 point ∧
      (∀ tape steps, observe (main37 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main37 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main37 cont).toProgram 96 point tape) ∧
      expectedSteps (main37 cont).toProgram 96 n point ≤ earlySteps37 n) ∨
    (¬ Early37 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main37Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main37At point σ0 L ∧ k0 ≤ prefixSteps37 n) := by
  rcases main37Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main37_early cont point init runs⟩
  · exact Or.inr h

end Prefix

section EarlyMain

private theorem pf37Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p37Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main37Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir37X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main37Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr37Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf37Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p37Delta n) = 0) (early : Early37 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main37Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf37_setupDir37X_of_geomKeys setup frame2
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
      pf37Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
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

public theorem main37Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p37Delta n) = 0) (early : Early37 point) (tape : BitTape) :
    ∃ k, Exec tape main37Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlyShape37 n := by
  have hn : 0 < n := p37t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf37_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main37Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  obtain ⟨k, e, hk⟩ := pf37Geom_early_main point m2 hn setupQ inputQ main early tape 0
  refine ⟨_, glue (nz2 (by omega) e), ?_⟩
  unfold lateEarlyShape37
  omega

public theorem main37_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p37Delta n) = 0) (early : Early37 point) :
    expectedSteps (main37 cont).toProgram 96 n point ≤ lateEarlyShape37 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main37_early cont point init fun tape ↦
    main37Prefix_early_main point init main early tape).2.2.2

public theorem earlySteps37_small_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (p37Delta n) ≠ 0 →
      (earlySteps37 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by
  refine ⟨(((Finset.range (2448 ^ 9 + 1)).sup earlySteps37 : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n h ↦ ?_⟩
  have hle : earlySteps37 n ≤ (Finset.range (2448 ^ 9 + 1)).sup earlySteps37 :=
    Finset.le_sup (f := earlySteps37)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (small37_le_exact h)))
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have W1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) :=
    Real.one_le_rpow x1 (by positivity)
  calc (earlySteps37 n : ℝ) ≤ (((Finset.range (2448 ^ 9 + 1)).sup earlySteps37 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) W1

public theorem main37_expected_early_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cont : Stmt) (n : ℕ) (point : Input n), Early37 point →
      expectedSteps (main37 cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) := by
  obtain ⟨C1, C10, h1⟩ := lateEarlyShape37_asymptotic hε
  obtain ⟨C2, C20, h2⟩ := earlySteps37_small_asymptotic hε
  refine ⟨C1 + C2, by linarith, fun cont n point early ↦ ?_⟩
  have W0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ C1 + C2 →
      ENNReal.ofReal (a * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) ≤
        ENNReal.ofReal ((C1 + C2) * ((n : ℝ) + 1) ^ ((17 : ℝ) / 9 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha W0)
  by_cases main : smallFlag74 n (p37Delta n) = 0
  · refine (main37_expected_early_main cont point main early).trans ?_
    refine le_trans ?_ (mono C1 (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  · obtain ⟨initial, init⟩ := initialState_some74 point
    rcases main37_cases cont point init with ⟨-, -, -, -, hE⟩ | ⟨ne, -⟩
    · refine hE.trans (le_trans ?_ (mono C2 (by linarith)))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h2 n main)
    · exact absurd early ne

end EarlyMain

section SE25

public theorem se25_boundary_cells (n : ℕ) :
    ¬ smW37 n dir74N ∧ ¬ smW37 n dir74Bits ∧ ¬ smW37 n dir74Rho ∧
      ¬ smW37 n (dir74Base .table) ∧ ¬ smW37 n dir74E ∧
      ¬ smW37 n low74Sampler ∧ ¬ smW37 n (low74Sampler + 1) ∧
      (∀ x, 192 ≤ x → x < 256 → x ≠ dir74Ans → ¬ smW37 n x) ∧
      (∀ x, x < 40 → ¬ smW37 n x) := by
  have dir : ∀ x, 192 ≤ x → x < 256 → x ≠ dir74Ans → ¬ smW37 n x := fun x l u ne h ↦ by
    have e : dir74Ans = 208 := rfl
    rcases (smW37_low_iff u).mp h with h | h <;> omega
  have tb : dir74Base .table = 224 + Region74.table.index := rfl
  have ti : Region74.table.index < 32 := by decide
  refine ⟨dir _ (by decide) (by decide) (by decide), dir _ (by decide) (by decide) (by decide),
    dir _ (by decide) (by decide) (by decide),
    dir _ (by rw [tb]; omega) (by rw [tb]; omega) (by rw [tb]; unfold dir74Ans; omega),
    dir _ (by decide) (by decide) (by decide), smW37_lt_40 (by decide),
    smW37_lt_40 (by decide), dir, fun x hx ↦ smW37_lt_40 hx⟩

public theorem se25_cross_small {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (x : Dir31Extra m n) (f : FrameOn (smW37 n) m m') :
    Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧ Dir31Extra m' n ∧
      (∀ a v, a < 40 → Holds m a v → Holds m' a v) := by
  have fit := segments_fit n
  have low := low_le_seg n
  exact ⟨sm37_static h f fun _ hx ↦ hx, sm37_ready rdy f fun _ hx ↦ hx, small37_extra x f,
    fun a v ha hv ↦ hv.frameOn f (by omega) (smW37_lt_40 ha)⟩

public theorem Main37At.of_smallFrame {n : ℕ} {point : Input n} {σ0 σ1 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L)
    (f : FrameOn (fun x ↦ smW37 n x ∧ x ≠ dir74Ans) σ0.memory σ1.memory)
    (r2 : σ1.reg 2 = σ0.reg 2) (r6 : σ1.reg 6 = σ0.reg 6) : Main37At point σ1 L := by
  have fit := segments_fit n
  have low := low_le_seg n
  have f' : FrameOn (smW37 n) σ0.memory σ1.memory := f.mono fun _ hx ↦ hx.1
  obtain ⟨st, rd, ex, -⟩ := se25_cross_small M.static M.ready M.extra f'
  have b := M.bern
  have s32 : ¬ (smW37 n low74Sampler ∧ low74Sampler ≠ dir74Ans) :=
    fun h ↦ smW37_lt_40 (by decide) h.1
  have s33 : ¬ (smW37 n (low74Sampler + 1) ∧ low74Sampler + 1 ≠ dir74Ans) :=
    fun h ↦ smW37_lt_40 (by decide) h.1
  have s208 : ¬ (smW37 n dir74Ans ∧ dir74Ans ≠ dir74Ans) := fun h ↦ h.2 rfl
  refine ⟨M.main, M.conn, ⟨?_, ?_, ?_, ?_⟩, st, rd, ?_, M.boundary, ex⟩
  · rw [r2]; exact b.mReg
  · rw [r6]; exact b.count
  · rw [f _ (by unfold low74Sampler; omega) s32]; exact b.rCell
  · rw [f _ (by unfold low74Sampler; omega) s33]; exact b.pCell
  · exact M.answer.frameOn f (by unfold dir74Ans; omega) s208

public theorem se25_prologue_regs {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    (σ : Store (wordWidth 96 n)) (h : Static74 σ.memory ctx L) :
    (∀ tape c, Exec tape sampler74Prologue σ c 12
      (.normal (sampler74PrologueStore σ n (ctx.Δ ^ 2) (table74Len ctx) (regionBase n .table))
        c)) ∧
    BernFamilyState (sampler74PrologueStore σ n (ctx.Δ ^ 2) (table74Len ctx)
      (regionBase n .table)) n (ctx.Δ ^ 2) low74Sampler (regionBase n .table) (table74Len ctx) :=
  ⟨(sampler74Prologue_exec h).1, (sampler74Prologue_exec h).2.1⟩

public theorem small37_eq_npPilot : BeyondImp037NPSmallSafe.small37 = small37 := rfl

public theorem body37Tail_safe {n : ℕ} {point : Input n} {Cat : Catalogue (wordWidth 96 n)}
    (hCat : BeyondImp037NPSmallSafe.InsideRule37 point Cat) {m5 : Mem (wordWidth 96 n)}
    {L : StaticData74 n} (static5 : Static74 m5 (main37Ctx point L) L)
    (main : smallFlag74 n (p37Delta n) = 0) :
    SafeAtG Cat (.seq (copyWordCell dir74E dir74Ans) (.seq small37 sampler74Prologue)) m5 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have cs := BeyondImp035NPTop.copyWordCell_memSpec (src := dir74E) (dst := dir74Ans)
    (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5.dirs.E
  refine SafeAtG.bind cs
    (SafeAtG.of_realFree_memSpec (BeyondImp035NPTop.copyWordCell_realFree _ _) cs) ?_
  rintro k6 m6 ⟨-, rfl⟩
  have static6 : Static74 (cellUpdate m5 dir74Ans
      (.word (BitVec.ofNat _ (main37Ctx point L).E))) (main37Ctx point L) L :=
    static5.cellUpdate_ans (by omega) _
  have ans6 : Holds (cellUpdate m5 dir74Ans (.word (BitVec.ofNat _ (main37Ctx point L).E)))
      208 (main37Ctx point L).E := cellUpdate_same _ _ _
  obtain ⟨hc, -, -⟩ := static5.small_hyps
  have sfit := segments_fit n
  have hE : (main37Ctx point L).E ≤ n := static5.E_eq ▸ sm_E_le hc
  have sm := BeyondImp037NPSmallSafe.small37_safe hCat static6 main ans6 (by omega)
  rw [small37_eq_npPilot] at sm
  exact SafeAtG.seq (P := fun _ ↦ True) sm
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ BeyondImp035NPTop.SafeAtG.sampler74Prologue

end SE25

end BeyondImp037Prefix

#print axioms BeyondImp037Prefix.pr37Patch_eq_patchWith
#print axioms BeyondImp037Prefix.main37Prefix_eq
#print axioms BeyondImp037Prefix.main37Body_eq
#print axioms BeyondImp037Prefix.main37_eq
#print axioms BeyondImp037Prefix.setupDir37_of_produceFrame
#print axioms BeyondImp037Prefix.produce74_spec37
#print axioms BeyondImp037Prefix.produceSteps37_eq
#print axioms BeyondImp037Prefix.Main37At.rho_cell
#print axioms BeyondImp037Prefix.Main37At.sampler
#print axioms BeyondImp037Prefix.Main37At.driver
#print axioms BeyondImp037Prefix.Main37At.ans_le
#print axioms BeyondImp037Prefix.pr37Body_run
#print axioms BeyondImp037Prefix.prefixSteps37_eq
#print axioms BeyondImp037Prefix.main37_flag_of_threshold
#print axioms BeyondImp037Prefix.small37_le_exact
#print axioms BeyondImp037Prefix.small37_lt_p37tN0
#print axioms BeyondImp037Prefix.main37_flag_disclosure
#print axioms BeyondImp037Prefix.early37_iff_of_main
#print axioms BeyondImp037Prefix.main37Dict_run
#print axioms BeyondImp037Prefix.main37Geom_run
#print axioms BeyondImp037Prefix.main37Prefix_run
#print axioms BeyondImp037Prefix.main37Prefix_cases
#print axioms BeyondImp037Prefix.main37_early
#print axioms BeyondImp037Prefix.main37_mainPath
#print axioms BeyondImp037Prefix.main37_mainPath_expected
#print axioms BeyondImp037Prefix.main37_cases
#print axioms BeyondImp037Prefix.main37Prefix_early_main
#print axioms BeyondImp037Prefix.main37_expected_early_main
#print axioms BeyondImp037Prefix.earlySteps37_small_asymptotic
#print axioms BeyondImp037Prefix.main37_expected_early_asymptotic
#print axioms BeyondImp037Prefix.se25_boundary_cells
#print axioms BeyondImp037Prefix.se25_cross_small
#print axioms BeyondImp037Prefix.Main37At.of_smallFrame
#print axioms BeyondImp037Prefix.se25_prologue_regs
#print axioms BeyondImp037Prefix.small37_eq_npPilot
#print axioms BeyondImp037Prefix.body37Tail_safe
