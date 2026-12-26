module

public import BeyondImp038DriverAudit
public import BeyondImp038ParamAudit
public import BeyondImp038SmallBoundAudit
public import BeyondImp037StageAudit
public import BeyondImp037NPDriverSafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Stage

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
open scoped ENNReal

@[expose] public def nsRounds38 : Stmt := .seq nsInitAll38 rounds38

@[expose] public def contRestWith (loop : Stmt) : Stmt := .seq fillPos31 (.seq loop main74Ret)

@[expose] public def cont38Rest : Stmt := .seq fillPos31 (.seq nsRounds38 main74Ret)

@[expose] public def cont38 : Stmt :=
  .seq draws34Prologue (.seq (smpPreDrawProgram 128) cont38Rest)

@[expose] public def main38Prefix : Stmt := prefixWith (pr38Patch 128) small37

@[expose] public def main38 (cont : Stmt) : Stmt :=
  .seq main38Prefix (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def main38Full : Stmt := main38 cont38

@[expose] public def stageSkeletonL (patch sm loop : Stmt) : Stmt :=
  .seq (prefixWith patch sm)
    (.seq (bernFamilyProgram low74Sampler)
      (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
        (.seq fillPos31 (.seq loop main74Ret)))))

public theorem cont_rest_eq :
    cont38Rest = contRestWith nsRounds38 ∧ cont37Rest = contRestWith rounds37 ∧
      nsRounds38 = .seq nsInitAll38 rounds38 :=
  ⟨rfl, rfl, rfl⟩

public theorem main38Prefix_eq :
    main38Prefix = prefixWith (pr38Patch 128) small37 ∧
      main37Prefix = prefixWith (pr37Patch 128) small37 :=
  ⟨rfl, rfl⟩

public theorem pr_patch_eq (C : ℕ) :
    pr38Patch C = .seq (p38DeltaProgram C) (.seq (setup74Bits C) (smallFlag74Program C)) ∧
      pr37Patch C = .seq (p37DeltaProgram C) (.seq (setup74Bits C) (smallFlag74Program C)) :=
  ⟨rfl, rfl⟩

public theorem stageSkeleton37_eq_L (patch sm drv : Stmt) :
    stageSkeleton37 patch sm drv = stageSkeletonL patch sm (rounds31Of drv) := rfl

public theorem main38Full_leaves :
    main38Full = stageSkeletonL (pr38Patch 128) small37
        (.seq nsInitAll38 (rounds31Of (round37DriverOf (round37Views bfs74) bfs74 piece38))) ∧
      main37Full = stageSkeletonL (pr37Patch 128) small37
        (rounds31Of (round37DriverOf (round37Views bfs74) bfs74 (piece37 bfs74))) ∧
      main38Full = main38 cont38 ∧
      cont38 = .seq draws34Prologue (.seq (smpPreDrawProgram 128) cont38Rest) :=
  ⟨rfl, rfl, rfl, rfl⟩

public abbrev FamPre38 : Type :=
  ∀ {n : ℕ}, Section74Context n → StaticData74 n → CacheFamily38 → Mem (wordWidth 96 n) → Prop

public abbrev FamPost38 : Type :=
  ∀ {n : ℕ}, Section74Context n → StaticData74 n → CacheFamily38 → CacheFamily38 →
    Mem (wordWidth 96 n) → Prop

@[expose] public def truePre38 : FamPre38 := fun _ _ _ _ ↦ True

@[expose] public def truePost38 : FamPost38 := fun _ _ _ _ _ ↦ True

public abbrev LoopCost38 : Type :=
  ∀ {n : ℕ} (ctx : Section74Context n), StaticData74 n → Draws33 ctx → ℕ

@[expose] public def Rounds38LoopSpecWith (Pre : FamPre38) (X : FamPost38)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 Ready ctx L raw u j0 ans0 m →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a = 0) → Pre ctx L F₀ m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds →
          ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        X ctx L F₀ F m' ∧
        k + potR38 L ctx.σ F₀ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV cgP T ctx L u j (Ds j) else 0) + cg * (ctx.activeRounds + 1) +
          potR38 L ctx.σ F

section Iface

variable {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
  {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {prog : Stmt} {cgV cgP cg : ℕ}

public theorem rounds38With_of_at (h : Rounds38LoopSpecAt Ready bfs T Kof prog cgV cgP cg) :
    Rounds38LoopSpecWith truePre38 truePost38 Ready bfs T Kof prog cgV cgP cg := by
  intro hbfs hR n ctx L raw u j0 ans0 F₀ m h32 hj hans hΔ rs ok h0 _
  refine MemSpec.mono (h hbfs hR ctx L raw u j0 ans0 F₀ m h32 hj hans hΔ rs ok h0) ?_
  rintro k m' ⟨a, s, f, Ds, F, hDs, ok', c', hk⟩
  exact ⟨a, s, f, Ds, F, hDs, ok', c', trivial, hk⟩

public theorem rounds38At_of_with {Pre : FamPre38} {X : FamPost38}
    (h : Rounds38LoopSpecWith Pre X Ready bfs T Kof prog cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (F : CacheFamily38)
      (m : Mem (wordWidth 96 n)), Pre ctx L F m) :
    Rounds38LoopSpecAt Ready bfs T Kof prog cgV cgP cg := by
  intro hbfs hR n ctx L raw u j0 ans0 F₀ m h32 hj hans hΔ rs ok h0
  refine MemSpec.mono (h hbfs hR ctx L raw u j0 ans0 F₀ m h32 hj hans hΔ rs ok h0
    (hPre ctx L F₀ m)) ?_
  rintro k m' ⟨a, s, f, Ds, F, hDs, ok', c', -, hk⟩
  exact ⟨a, s, f, Ds, F, hDs, ok', c', hk⟩

end Iface

section Block

variable {n : ℕ}

public theorem nsRounds38_with {Pre : FamPre38} {X : FamPost38} {Kof : ℕ → RoundConsts74}
    {cgV cgP cg : ℕ}
    (hspec : Rounds38LoopSpecWith Pre X (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds38 cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m : Mem (wordWidth 96 n)),
      Static74 m ctx L → CacheFamilyOK38 ctx L CacheFamily38.init m →
        Pre ctx L CacheFamily38.init m)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)) (hn : 32 ≤ n)
    (hj : (j0 : ℕ) = 0) (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m) :
    MemSpec nsRounds38 m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
          Piece38Ok (Kof n) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        X ctx L CacheFamily38.init F m' ∧
        k ≤ nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
          cg * (ctx.activeRounds + 1) + potR38 L ctx.σ F := by
  unfold nsRounds38
  refine MemSpec.bind (nsInitAll38_spec hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, st1, F1, hk1⟩
  refine MemSpec.mono (hspec bfs74_seeds bfsReady74_ansFrame ctx L raw u j0 ans0
    CacheFamily38.init m1 hn hj hans hΔ (roundState36_nsInit38 hn hj rs F1) ok (fun _ _ ↦ rfl)
    (hPre ctx L m1 st1 ok)) ?_
  rintro k2 m2 ⟨hans2, st2, F2, Ds, F, hDs, ok2, calls2, x2, hk2⟩
  rw [potR38_init] at hk2
  exact ⟨hans2, st2, (F1.mono fun a h ↦ Or.inl h).trans (F2.mono fun a h ↦ Or.inr h), Ds, F,
    hDs, ok2, calls2, x2, by omega⟩

end Block

@[expose] public def Loop38ChargedAt (cost : LoopCost38) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
    MemSpec nsRounds38 m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      k ≤ cost ctx L u

@[expose] public def Loop38Charge (X : FamPost38) (Kof : ℕ → RoundConsts74) (cgV cgP cg : ℕ)
    (cost : LoopCost38) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38)
    (m : Mem (wordWidth 96 n)),
    32 ≤ n → ctx.Δ ^ 2 ≤ n → Static74 m ctx L →
    (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
      Piece38Ok (Kof n) ctx L u j p (Ds j p)) →
    CacheFamilyOK38 ctx L F m → (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) →
    X ctx L CacheFamily38.init F m →
    nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round38MachineCost cgV cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
      cg * (ctx.activeRounds + 1) + potR38 L ctx.σ F ≤ cost ctx L u

public theorem loop38Charged_of {Pre : FamPre38} {X : FamPost38} {Kof : ℕ → RoundConsts74}
    {cgV cgP cg : ℕ} {cost : LoopCost38}
    (hspec : Rounds38LoopSpecWith Pre X (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds38 cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m : Mem (wordWidth 96 n)),
      Static74 m ctx L → CacheFamilyOK38 ctx L CacheFamily38.init m →
        Pre ctx L CacheFamily38.init m)
    (hch : Loop38Charge X Kof cgV cgP cg cost) : Loop38ChargedAt cost := by
  intro n ctx L raw u j0 ans0 m hn hj hans hΔ rs
  refine MemSpec.mono (nsRounds38_with hspec hPre ctx L raw u j0 ans0 m hn hj hans hΔ rs) ?_
  rintro k m' ⟨a, st, f, Ds, F, hDs, ok, calls, x, hk⟩
  exact ⟨a, st, f, hk.trans (hch ctx L u Ds F m' hn hΔ st hDs ok calls x)⟩

@[expose] public noncomputable def cont38Cost (cost : LoopCost38) {n : ℕ}
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) : ℝ :=
  (cost ctx L u : ℝ) + ((23 * n + 24 : ℕ) : ℝ)

public theorem cont38Cost_nonneg (cost : LoopCost38) {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) : 0 ≤ cont38Cost cost ctx L u := by
  unfold cont38Cost; positivity

section Main

public structure Main38At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p38Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main38Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main38Ctx point L))
  static : Static74 σ0.memory (main38Ctx point L) L
  ready : BfsReady74 (main38Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
  boundary : L.B * p38Delta n ≤ 24 * n * Nat.clog 2 (n + 2)
  extra : Dir31Extra σ0.memory n

variable {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}

public theorem Main38At.rho_cell (M : Main38At point σ0 L) :
    Holds σ0.memory dir74Rho (p38Rho n) ∧ (main38Ctx point L).Δ ^ 2 = p38Rho n := by
  have e := p38t_main_rho_eq M.main
  refine ⟨?_, e.symm⟩
  rw [e]
  exact M.static.dirs.rho

public theorem Main38At.sampler (M : Main38At point σ0 L) :
    0 < n ∧ (main38Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main38Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main38Ctx point L) ≤ regionBase n .staticData := by
  have le : (main38Ctx point L).Δ ^ 2 ≤ n := p38t_main_sq_le M.main
  exact ⟨p38t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem Main38At.driver (M : Main38At point σ0 L) :
    32 ≤ n ∧ (main38Ctx point L).Δ ^ 2 ≤ n ∧ 25 ≤ (main38Ctx point L).Δ ∧
      24 * Nat.clog 2 (n + 2) < (main38Ctx point L).Δ := by
  have h := p38t_main_n_gt_pow M.main
  have : (32 : ℕ) ≤ 24 ^ 8 := by norm_num
  exact ⟨by omega, p38t_main_sq_le M.main, p38t_main_delta_ge M.main, p38t_main_clog_lt M.main⟩

public theorem Main38At.ans_le (M : Main38At point σ0 L) :
    max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ)
        ≤ n ∧
      max (main38Ctx point L).E
          (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ) <
        2 ^ wordWidth 96 n := by
  have h := (main35_ans_le M.static).1
  have fit := segments_fit n
  have low := low_le_seg n
  exact ⟨h, by omega⟩

end Main

public theorem mn38_join {n w : ℕ} (point : Input n) (L : StaticData74 n) {m : Mem w}
    (st : Static74 m (main38Ctx point L) L) :
    UDG.Spec.exactDiameter point =
        ((answerAfter35 (main38Ctx point L) L
          (max (main38Ctx point L).E
            (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
          (main38Ctx point L).activeRounds : ℕ) : ℕ∞) ∧
      answerAfter35 (main38Ctx point L) L
          (max (main38Ctx point L).E
            (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
          (main38Ctx point L).activeRounds =
        max (main38Ctx point L).E
          (max (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ)
            (largeEccMax35 (main38Ctx point L) L)) := by
  have val := exactDiameter_eq_answerAfter35 point (L.E (UDG.Spec.unitDiskGraph point))
    (p38Delta n) st
  obtain ⟨hc, -, hclose⟩ := st.small_hyps
  have he := ediam_eq35 (main38Ctx point L) L hc hclose
  rw [← st.E_eq] at he
  refine ⟨val, ?_⟩
  have e := (ediam_eq_answerAfter35 st).symm.trans he
  exact_mod_cast e

@[expose] public def produceSteps38 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p38Delta n)

public theorem setupDir38_of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir38 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir38 m' n := by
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

public theorem produce74_spec38 {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir38 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p38Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main38Ctx point L) L ∧
      BfsReady74 (main38Ctx point L).point m' ∧
      L.B * p38Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps38 n := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := p38t_main_pos main
  have hΔ := p38t_main_clog_le main
  have hΔn := p38Delta_le_self n
  have hΔpos : 0 < p38Delta n := by have := p38t_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p38Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setupDir38_of_produceFrame setup f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p38Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setupDir38_of_produceFrame setup₁ f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p38Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p38Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p38Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p38Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceSteps38 produceBound74 at *
  omega

public theorem pr38Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p38Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main37Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main37Body σ c k (.normal σ0 c) ∧ Main38At point σ0 L ∧
        k ≤ produceSteps38 n +
          BeyondImp038SmallBound.pr38SmallStepsOf cSm37 (p38Delta n) n + 16) := by
  have hn : 0 < n := p38t_main_pos main
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
    have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
      produce74_spec38 point setup.toSetupDir38 input ready main conn tape c σ hσ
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
    have static6 : Static74 σ6.memory (main38Ctx point L) L := by
      rw [m6]; exact static5.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main38Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main38Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
      BeyondImp038SmallBound.small37_spec_steps38 static6 ready6 (p38t_main_sq_le main)
        (p38t_main_pow_eight_le main) hB ans6 tape c σ6 rfl
    have extra7 : Dir31Extra σ7.memory n := small37_extra extra6 f7
    obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main38Ctx point L).Δ ^ 2)
      (table74Len (main38Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB, extra8⟩, ?_⟩
    have eΔ : (main38Ctx point L).Δ = p38Delta n := rfl
    rw [eΔ] at hk7
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p38Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main37Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

section Cont

variable {n : ℕ}

public theorem mn38_rest_core {P : ℕ → Mem (wordWidth 96 n) → Prop}
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main38Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main38Ctx point L).rounds * ((2 * (main38Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main38Ctx point L) L t
      (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (main38Ctx point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (main38Ctx point L).Δ ^ 2) l)
    (hloop : ∀ m1 : Mem (wordWidth 96 n),
      RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main38Ctx point L) L t
        (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main38Ctx point L).Δ ^ 2) z))
        ⟨0, rounds31_pos _⟩
        (max (main38Ctx point L).E
          (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ)) m1 →
      MemSpec nsRounds38 m1 fun k m' ↦
        Holds m' dir74Ans (answerAfter35 (main38Ctx point L) L
          (max (main38Ctx point L).E
            (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
          (main38Ctx point L).activeRounds) ∧ P k m') :
    ∃ k1 k2 : ℕ, k1 ≤ 23 * n + 21 ∧ (∃ m2, P k2 m2) ∧
      ∀ suffix : BitTape, Exec suffix cont38Rest out 0 (k1 + (k2 + (2 + 1)))
        (.returned (UDG.Spec.exactDiameter point)) := by
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (main38Ctx point L) (by have := delta_le_of_sq_le hΔ; omega)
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
  have D1 := drawsAt34_of_smpArray (main38Ctx point L) cap inv.arr hlen z

  obtain ⟨k1, s1, e1, clean, F2, hk1⟩ :=
    fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1 (fun _ ↦ false) 0 out rfl
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2

  obtain ⟨val, join⟩ := mn38_join point L st
  obtain ⟨h0, h1'⟩ := main35_ans_le st
  have h1 : answerAfter35 (main38Ctx point L) L
      (max (main38Ctx point L).E
        (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      (main38Ctx point L).activeRounds ≤ n := join ▸ h1'
  have nl := lay31_n_lt n
  have RS : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main38Ctx point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main38Ctx point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      s1.memory :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩

  obtain ⟨k2, s2, e2, cell, hP⟩ := hloop s1.memory RS (fun _ ↦ false) 0 s1 rfl
  refine ⟨k1, k2, hk1, ⟨s2.memory, hP⟩, fun suffix ↦ ?_⟩
  rw [val]
  unfold cont38Rest
  exact Exec.seqNormal (e1.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
    (Exec.seqNormal (e2.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 nl)))

public theorem mn38_rest_pot {Pre : FamPre38} {X : FamPost38} {Kof : ℕ → RoundConsts74}
    {cgV cgP cg : ℕ}
    (hspec : Rounds38LoopSpecWith Pre X (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds38 cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m : Mem (wordWidth 96 n)),
      Static74 m ctx L → CacheFamilyOK38 ctx L CacheFamily38.init m →
        Pre ctx L CacheFamily38.init m)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main38Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main38Ctx point L).rounds * ((2 * (main38Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main38Ctx point L) L t
      (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (main38Ctx point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (main38Ctx point L).Δ ^ 2) l) :
    ∃ steps : ℕ,
      (∀ suffix : BitTape, Exec suffix cont38Rest out 0 steps
        (.returned (UDG.Spec.exactDiameter point))) ∧
      ∃ (m' : Mem (wordWidth 96 n))
        (Ds : Fin (main38Ctx point L).rounds → Fin L.count → Piece36Run (main38Ctx point L))
        (F : CacheFamily38),
        Static74 m' (main38Ctx point L) L ∧
        (∀ j : Fin (main38Ctx point L).rounds, (j : ℕ) < (main38Ctx point L).activeRounds →
          ∀ p ∈ selected35 (main38Ctx point L) L,
            Piece38Ok (Kof n) (main38Ctx point L) L
              (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                ((main38Ctx point L).Δ ^ 2) z)) j p (Ds j p)) ∧
        CacheFamilyOK38 (main38Ctx point L) L F m' ∧
        (∀ t g : ℕ, (F t g).a ≤ (main38Ctx point L).activeRounds) ∧
        X (main38Ctx point L) L CacheFamily38.init F m' ∧
        steps ≤ (23 * n + 24) + nsInitCost38 n L (main38Ctx point L).Δ +
          ∑ j : Fin (main38Ctx point L).rounds,
            (if (j : ℕ) < (main38Ctx point L).activeRounds then
              round38MachineCost cgV cgP (bfsSteps74 bs74CB) (main38Ctx point L) L
                (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                  ((main38Ctx point L).Δ ^ 2) z)) j (Ds j) else 0) +
          cg * ((main38Ctx point L).activeRounds + 1) + potR38 L (main38Ctx point L).σ F := by
  have ans0 := (main35_ans_le (mn31_base_frame base
    (FrameOn.refl (W := mn31W n) σ1.memory) fun a h ↦ h).1).1
  obtain ⟨k1, k2, hk1, ⟨m2, st2, Ds, F, hDs, ok2, calls2, x2, hk2⟩, ex⟩ :=
    mn38_rest_core (P := fun k m' ↦ Static74 m' (main38Ctx point L) L ∧
      ∃ (Ds : Fin (main38Ctx point L).rounds → Fin L.count → Piece36Run (main38Ctx point L))
        (F : CacheFamily38),
        (∀ j : Fin (main38Ctx point L).rounds, (j : ℕ) < (main38Ctx point L).activeRounds →
          ∀ p ∈ selected35 (main38Ctx point L) L,
            Piece38Ok (Kof n) (main38Ctx point L) L
              (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                ((main38Ctx point L).Δ ^ 2) z)) j p (Ds j p)) ∧
        CacheFamilyOK38 (main38Ctx point L) L F m' ∧
        (∀ t g : ℕ, (F t g).a ≤ (main38Ctx point L).activeRounds) ∧
        X (main38Ctx point L) L CacheFamily38.init F m' ∧
        k ≤ nsInitCost38 n L (main38Ctx point L).Δ +
          ∑ j : Fin (main38Ctx point L).rounds,
            (if (j : ℕ) < (main38Ctx point L).activeRounds then
              round38MachineCost cgV cgP (bfsSteps74 bs74CB) (main38Ctx point L) L
                (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                  ((main38Ctx point L).Δ ^ 2) z)) j (Ds j) else 0) +
          cg * ((main38Ctx point L).activeRounds + 1) + potR38 L (main38Ctx point L).σ F)
      point L h32 hΔ t base z l out hlen inv fun m1 RS ↦
        (nsRounds38_with hspec hPre (main38Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ m1 h32 rfl
          (by have := word_big n; have := lay31_n_lt n; omega) hΔ RS).mono
          fun k m' ⟨a, st, _, Ds, F, hDs, ok, calls, x, hk⟩ ↦
            ⟨a, st, Ds, F, hDs, ok, calls, x, hk⟩
  exact ⟨k1 + (k2 + (2 + 1)), ex, m2, Ds, F, st2, hDs, ok2, calls2, x2, by omega⟩

public theorem mn38_rest_free {cost : LoopCost38} (hspec : Loop38ChargedAt cost)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main38Ctx point L).Δ ^ 2 ≤ n)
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
        (hspec (main38Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ m1 h32 rfl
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

end Cont

section Path

variable {n : ℕ}

public theorem mn38_stage {cost : LoopCost38} (hspec : Loop38ChargedAt cost)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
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
    mn38_rest_free hspec point L h32 le t base1 z⟩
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

public theorem mn38_mainPath {cost : LoopCost38} (hspec : Loop38ChargedAt cost)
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
      mn38_stage hspec point M ⟨0, pos⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  have e : uavg (fun U : Fin 1 → Fin ((main38Ctx point L).Δ ^ 2) → Fin n ↦
        cont38Cost cost (main38Ctx point L) L (draws33Of U)) =
      uavg (fun u : Draws33 (main38Ctx point L) ↦ cont38Cost cost (main38Ctx point L) L u) :=
    uavg_draws33Of (fun u ↦ cont38Cost cost (main38Ctx point L) L u)
  simp only [e, one_mul, Nat.cast_zero, add_zero] at ex
  exact ex

public theorem mn38_sum_split (hn : 0 < n) (cost : LoopCost38) (ctx : Section74Context n)
    (L : StaticData74 n) (r : ℕ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont38Cost cost ctx L u)) =
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((cost ctx L u : ℕ) : ℝ))) +
      ((23 * n + 24 : ℕ) : ℝ≥0∞) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have e : ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ cont38Cost cost ctx L u)) =
      ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((cost ctx L u : ℕ) : ℝ))) +
        ((23 * n + 24 : ℕ) : ℝ≥0∞) := by
    have h0 : 0 ≤ uavg (fun u : Draws33 ctx ↦ ((cost ctx L u : ℕ) : ℝ)) := by
      have := uavg_mono (f := fun _ : Draws33 ctx ↦ (0 : ℝ))
        (g := fun u : Draws33 ctx ↦ ((cost ctx L u : ℕ) : ℝ))
        (fun _ ↦ Nat.cast_nonneg _)
      rwa [uavg_const] at this
    unfold cont38Cost
    rw [uavg_add, uavg_const, ENNReal.ofReal_add h0 (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn38_mainPath_split {cost : LoopCost38} (hspec : Loop38ChargedAt cost)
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
                ((cost (main38Ctx point L) L u : ℕ) : ℝ))) := by
  obtain ⟨F1, F2, F5, ex⟩ := mn38_mainPath hspec point init prefixRun M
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

end Path

section Concrete

variable {n : ℕ}

public theorem truePre38_init {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) (_ : Static74 m ctx L)
    (_ : CacheFamilyOK38 ctx L CacheFamily38.init m) :
    truePre38 ctx L CacheFamily38.init m := trivial

public theorem rounds38_specWith {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds38LoopSpecWith truePre38 truePost38 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds38
      cgV33 cgP cg :=
  rounds38With_of_at (rounds38_spec hcg h16 rep Cpos C1pos lin)

public theorem mn38_rest_pot_concrete {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main38Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main38Ctx point L).rounds * ((2 * (main38Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main38Ctx point L) L t
      (max (main38Ctx point L).E (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (main38Ctx point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (main38Ctx point L).Δ ^ 2) l) :
    ∃ steps : ℕ,
      (∀ suffix : BitTape, Exec suffix cont38Rest out 0 steps
        (.returned (UDG.Spec.exactDiameter point))) ∧
      ∃ (m' : Mem (wordWidth 96 n))
        (Ds : Fin (main38Ctx point L).rounds → Fin L.count → Piece36Run (main38Ctx point L))
        (F : CacheFamily38),
        Static74 m' (main38Ctx point L) L ∧
        (∀ j : Fin (main38Ctx point L).rounds, (j : ℕ) < (main38Ctx point L).activeRounds →
          ∀ p ∈ selected35 (main38Ctx point L) L,
            Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (main38Ctx point L) L
              (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                ((main38Ctx point L).Δ ^ 2) z)) j p (Ds j p)) ∧
        CacheFamilyOK38 (main38Ctx point L) L F m' ∧
        (∀ t g : ℕ, (F t g).a ≤ (main38Ctx point L).activeRounds) ∧
        steps ≤ (23 * n + 24) + nsInitCost38 n L (main38Ctx point L).Δ +
          ∑ j : Fin (main38Ctx point L).rounds,
            (if (j : ℕ) < (main38Ctx point L).activeRounds then
              round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) (main38Ctx point L) L
                (draws33Of (smpReadTable out.memory (lay33Draws n) 1
                  ((main38Ctx point L).Δ ^ 2) z)) j (Ds j) else 0) +
          cg * ((main38Ctx point L).activeRounds + 1) + potR38 L (main38Ctx point L).σ F := by
  obtain ⟨steps, ex, m', Ds, F, st, hDs, ok, calls, -, hk⟩ :=
    mn38_rest_pot (rounds38_specWith hcg h16 rep Cpos C1pos lin) truePre38_init point L h32 hΔ t
      base z l out hlen inv
  exact ⟨steps, ex, m', Ds, F, st, hDs, ok, calls, hk⟩

public theorem loop38Charged_concrete {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) {cost : LoopCost38}
    (hch : Loop38Charge truePost38 (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
      cgV33 cgP cg cost) :
    Loop38ChargedAt cost :=
  loop38Charged_of (rounds38_specWith hcg h16 rep Cpos C1pos lin) truePre38_init hch

public theorem mn38_mainPath_concrete {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) {cost : LoopCost38}
    (hch : Loop38Charge truePost38 (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
      cgV33 cgP cg cost)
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
                ((cost (main38Ctx point L) L u : ℕ) : ℝ))) :=
  mn38_mainPath_split (loop38Charged_concrete hcg h16 rep Cpos C1pos lin hch) point init
    prefixRun M

end Concrete

section Proj

variable {n : ℕ}

@[expose] public def RoundState38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (F : CacheFamily38) (m : Mem (wordWidth 96 n)) : Prop :=
  RoundState36 Ready ctx L raw u j ans m ∧ CacheFamilyOK38 ctx L F m ∧
    ∀ t g : ℕ, (F t g).a ≤ j

public theorem RoundState38.proj
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (h : RoundState38 Ready ctx L raw u j ans F m) : RoundState36 Ready ctx L raw u j ans m :=
  h.1

public theorem views37_keep_family38
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg : Stmt} {T : ℕ → ℕ} {cgV : ℕ}
    (hV : Round37ViewsSpec Ready bfs T viewsProg cgV) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState38 Ready ctx L raw u j ans F m) :
    MemSpec viewsProg m fun k m' ↦
      RoundState38 Ready ctx L raw u j ans F m' ∧ Keep37 ctx L u j m' ∧
      FrameOn (views31Writes n) m m' ∧ k ≤ views37Det T cgV ctx j := by
  obtain ⟨rs36, ok, calls⟩ := rs
  refine MemSpec.mono (hV hbfs ctx L raw u j ans m hn jc rs36) ?_
  rintro k m' ⟨rs', kp, f, hk⟩
  exact ⟨⟨rs', cacheFamilyOK38_frame_low ok f fun a h ↦ BeyondImp038Driver.round31_low38 (views31_round31_38 h),
    calls⟩, kp, f, hk⟩

@[expose] public def TypeFun36 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type36Run n) :
    Prop :=
  r.Ok K ctx L u j p t ∧
    ((t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) ∧
    (0 < (t : ℕ) →
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU)

public theorem type38Rec_proj {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type36Run n}
    (h : Type38Rec K ctx L Ps padS padD u j p t r) : TypeFun36 K ctx L u j p t r :=
  ⟨h.ok, h.zero, fun ht ↦ ⟨h.hu ht, h.cum ht⟩⟩

public theorem type36Rec_proj {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type36Run n}
    (h : Type36Rec K ctx L Ps padS padD u j p t r) : TypeFun36 K ctx L u j p t r := by
  obtain ⟨ok, z, rest⟩ := h
  exact ⟨ok, z, fun ht ↦ ⟨(rest ht).1, (rest ht).2.1⟩⟩

@[expose] public def PieceFun36 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece36Run ctx) : Prop :=
  (∀ t, TypeFun36 K ctx L u j p t (X.tr t)) ∧
  (∀ s ∈ L.piece p ∩ L.bd,
    RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (X.o13 s)) ∧
  (∀ s ∈ L.piece p ∩ L.bd, X.bdCost s ≤
    76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
    220 * (X.o13 s).length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510) ∧
  (∀ v ∈ L.piece p \ L.bd, X.next v = (X.tr (lastType ctx)).cum v) ∧
  (∀ v ∈ L.piece p,
    RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (X.next v))

public theorem piece38Ok_proj {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count}
    {X : Piece36Run ctx} (h : Piece38Ok K ctx L u j p X) : PieceFun36 K ctx L u j p X := by
  obtain ⟨ht, r1, r2, r3, r4⟩ := h
  exact ⟨fun t ↦ type38Rec_proj (ht t), r1, r2, r3, r4⟩

public theorem piece36Ok_proj {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count}
    {X : Piece36Run ctx} (h : Piece36Ok K ctx L u j p X) : PieceFun36 K ctx L u j p X := by
  obtain ⟨ht, r1, r2, r3, r4⟩ := h
  exact ⟨fun t ↦ type36Rec_proj (ht t), r1, r2, r3, r4⟩

end Proj

public abbrev RoundPre36 : Type :=
  ∀ {n : ℕ} (ctx : Section74Context n), StaticData74 n → Fin ctx.rounds → Mem (wordWidth 96 n) →
    Prop

@[expose] public def famPre38 : RoundPre36 := fun ctx L j m ↦
  ∃ F₀ : CacheFamily38, CacheFamilyOK38 ctx L F₀ m ∧ ∀ t g : ℕ, (F₀ t g).a ≤ j

@[expose] public def RoundFun36At
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (Pre : RoundPre36) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → ctx.Δ ^ 2 ≤ n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState36 Ready ctx L raw u j ans m → Pre ctx L j m →
    MemSpec prog m fun _ m' ↦
      RoundState36 Ready ctx L raw u j' (max ans (roundReadout35 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧
      FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ D : Fin L.count → Piece36Run ctx,
        ∀ p ∈ selected35 ctx L, PieceFun36 (Kof n) ctx L u j p (D p)

section ProjRound

variable {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
  {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {prog : Stmt} {cgV cgP : ℕ}

public theorem round38_fun (h : Round38DriverSpecAt Ready bfs T Kof prog cgV cgP) :
    RoundFun36At Ready bfs T Kof famPre38 prog := by
  intro hbfs hR n ctx L raw u j j' ans m h32 hΔ hj hj' c hans rs ⟨F₀, ok, calls⟩
  refine MemSpec.mono (h hbfs hR ctx L raw u j j' ans F₀ m h32 hΔ hj hj' c hans rs ok calls) ?_
  rintro k m' ⟨rs', same, f, D, F, hD, -, -, -⟩
  exact ⟨rs', same, f, D, fun p hp ↦ piece38Ok_proj (hD p hp)⟩

public theorem round37_fun (h : Round37DriverSpecAt Ready bfs T Kof prog cgV cgP) :
    RoundFun36At Ready bfs T Kof (fun _ _ _ _ ↦ True) prog := by
  intro hbfs hR n ctx L raw u j j' ans m h32 hΔ hj hj' c hans rs _
  refine MemSpec.mono (h hbfs hR ctx L raw u j j' ans m h32 hΔ hj hj' c hans rs) ?_
  rintro k m' ⟨rs', same, f, D, hD, -⟩
  exact ⟨rs', same, f.mono fun a ha ↦ Or.inl ha, D, fun p hp ↦ piece36Ok_proj (hD p hp)⟩

end ProjRound

@[expose] public def LoopFun36At (prog : Stmt) (W : ℕ → ℕ → Prop) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
    MemSpec prog m fun _ m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (W n) m m'

public theorem nsRounds38_fun {Pre : FamPre38} {X : FamPost38} {Kof : ℕ → RoundConsts74}
    {cgV cgP cg : ℕ}
    (hspec : Rounds38LoopSpecWith Pre X (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof rounds38 cgV cgP cg)
    (hPre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m : Mem (wordWidth 96 n)),
      Static74 m ctx L → CacheFamilyOK38 ctx L CacheFamily38.init m →
        Pre ctx L CacheFamily38.init m) :
    LoopFun36At nsRounds38 fun n a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a := by
  intro n ctx L raw u j0 ans0 m hn hj hans hΔ rs
  exact (nsRounds38_with hspec hPre ctx L raw u j0 ans0 m hn hj hans hΔ rs).mono
    fun _ _ ⟨a, st, f, _⟩ ↦ ⟨a, st, f⟩

public theorem rounds37_fun {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (h : Rounds37LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) Kof
      rounds37 cgV cgP cg) :
    LoopFun36At rounds37 loop31Writes := by
  intro n ctx L raw u j0 ans0 m hn hj hans hΔ rs
  exact (h bfs74_seeds bfsReady74_ansFrame ctx L raw u j0 ans0 m hn hj hans hΔ rs).mono
    fun _ _ ⟨a, st, f, _⟩ ↦ ⟨a, st, f⟩

public theorem loops_same_functional {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    LoopFun36At nsRounds38 (fun n a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) ∧
      LoopFun36At rounds37 loop31Writes ∧
      RoundFun36At (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
        (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) famPre38 round38Driver ∧
      RoundFun36At (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
        (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (fun _ _ _ _ ↦ True)
        round37Driver :=
  ⟨nsRounds38_fun (rounds38_specWith hcg h16 rep Cpos C1pos lin) truePre38_init,
    rounds37_fun (rounds37_spec hcg h16 rep Cpos C1pos lin),
    round38_fun (round38Driver_spec hcg rep Cpos C1pos lin),
    round37_fun (round37Driver_spec hcg rep Cpos C1pos lin)⟩

public abbrev CatOf38 : Type := ∀ {n : ℕ}, Input n → Catalogue (wordWidth 96 n)

public abbrev CtxOf38 : Type := ∀ {n : ℕ}, Input n → StaticData74 n → Section74Context n

@[expose] public def Loop38SafeAt (Cat : CatOf38) (ctxOf : CtxOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    (u : Draws33 (ctxOf point L)) (j0 : Fin (ctxOf point L).rounds) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → (ctxOf point L).Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j0 ans0 m →
    SafeAtG (Cat point) nsRounds38 m

section NP

variable {n : ℕ}

public theorem cont38Rest_safeOf {Cat : CatOf38} {ctxOf : CtxOf38} (hL : Loop38SafeAt Cat ctxOf)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (t : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (ctxOf point L) L t
      (max (ctxOf point L).E (smallEccMax35 L (ctxOf point L).graph (ctxOf point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (ctxOf point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (ctxOf point L).Δ ^ 2) l) :
    SafeAtG (Cat point) cont38Rest out.memory := by
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (ctxOf point L) (by have := delta_le_of_sq_le hΔ; omega)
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
  have D1 := drawsAt34_of_smpArray (ctxOf point L) cap inv.arr hlen z
  unfold cont38Rest
  have hF := fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1
  refine SafeAtG.bind hF (SafeAtG.of_realFree_memSpec rfl hF) ?_
  rintro k1 m1 ⟨clean, F2, hk1⟩
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2
  obtain ⟨h0, h1⟩ := main35_ans_le st
  have nl := lay31_n_lt n
  have RS : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((ctxOf point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (ctxOf point L).E (smallEccMax35 L (ctxOf point L).graph (ctxOf point L).Δ)) m1 :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩
  exact SafeAtG.seq (hL point L t _ ⟨0, rounds31_pos _⟩ _ m1 h32 rfl (by omega) hΔ RS)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

end NP

@[expose] public def Cont38RestSafe (Cat : CatOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
    Main38At point σ0 L →
    ∀ (t : Fin (table74Len (main38Ctx point L)) → Bool) (m1 : Mem (wordWidth 96 n)),
      Base31 (main38Ctx point L) L t
        (max (main38Ctx point L).E
          (smallEccMax35 L (main38Ctx point L).graph (main38Ctx point L).Δ)) m1 →
      ∀ (l : List (Fin n)) (out : Mem (wordWidth 96 n)),
        l.length = 1 * (main38Ctx point L).Δ ^ 2 →
        SmpPreInv out m1 128 (lay31Draws n) (1 * (main38Ctx point L).Δ ^ 2) l →
        SafeAtG (Cat point) cont38Rest out

public theorem cont38RestSafe_of {Cat : CatOf38}
    (hL : Loop38SafeAt Cat (fun point L ↦ main38Ctx point L)) : Cont38RestSafe Cat :=
  fun point _σ0 L M t m1 base l out hlen inv ↦
    cont38Rest_safeOf (ctxOf := fun point L ↦ main38Ctx point L) hL point L M.driver.1
      M.sampler.2.1 t (σ1 := Store.erasedRegs m1) base ⟨0, M.sampler.1⟩ l
      (Store.erasedRegs out) hlen inv

public theorem loop38SafeAt_main37Ctx {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Loop38SafeAt (fun point ↦ BaselineEntry37 point)
      (fun point L ↦ main37Ctx point L) :=
  fun _point _L raw u j0 ans0 _m hn hj hans hΔ rs ↦
    nsInit_rounds38_safe rep Cpos C1pos lin raw u j0 ans0 hn hj hans hΔ rs

public theorem cont38Rest_safe_main37Ctx {n : ℕ} {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main37Ctx point L) L t
      (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (main37Ctx point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (main37Ctx point L).Δ ^ 2) l) :
    SafeAtG (BaselineEntry37 point) cont38Rest out.memory :=
  cont38Rest_safeOf (Cat := fun point ↦ BaselineEntry37 point)
    (ctxOf := fun point L ↦ main37Ctx point L) (loop38SafeAt_main37Ctx rep Cpos C1pos lin)
    point L h32 hΔ t base z l out hlen inv

end BeyondImp038Stage

#print axioms BeyondImp038Stage.cont_rest_eq
#print axioms BeyondImp038Stage.main38Prefix_eq
#print axioms BeyondImp038Stage.pr_patch_eq
#print axioms BeyondImp038Stage.stageSkeleton37_eq_L
#print axioms BeyondImp038Stage.main38Full_leaves
#print axioms BeyondImp038Stage.rounds38With_of_at
#print axioms BeyondImp038Stage.rounds38At_of_with
#print axioms BeyondImp038Stage.nsRounds38_with
#print axioms BeyondImp038Stage.loop38Charged_of
#print axioms BeyondImp038Stage.cont38Cost_nonneg
#print axioms BeyondImp038Stage.Main38At.rho_cell
#print axioms BeyondImp038Stage.Main38At.sampler
#print axioms BeyondImp038Stage.Main38At.driver
#print axioms BeyondImp038Stage.Main38At.ans_le
#print axioms BeyondImp038Stage.mn38_join
#print axioms BeyondImp038Stage.setupDir38_of_produceFrame
#print axioms BeyondImp038Stage.produce74_spec38
#print axioms BeyondImp038Stage.pr38Body_run
#print axioms BeyondImp038Stage.mn38_rest_core
#print axioms BeyondImp038Stage.mn38_rest_pot
#print axioms BeyondImp038Stage.mn38_rest_free
#print axioms BeyondImp038Stage.mn38_stage
#print axioms BeyondImp038Stage.mn38_mainPath
#print axioms BeyondImp038Stage.mn38_sum_split
#print axioms BeyondImp038Stage.mn38_mainPath_split
#print axioms BeyondImp038Stage.truePre38_init
#print axioms BeyondImp038Stage.rounds38_specWith
#print axioms BeyondImp038Stage.mn38_rest_pot_concrete
#print axioms BeyondImp038Stage.loop38Charged_concrete
#print axioms BeyondImp038Stage.mn38_mainPath_concrete
#print axioms BeyondImp038Stage.RoundState38.proj
#print axioms BeyondImp038Stage.views37_keep_family38
#print axioms BeyondImp038Stage.type38Rec_proj
#print axioms BeyondImp038Stage.type36Rec_proj
#print axioms BeyondImp038Stage.piece38Ok_proj
#print axioms BeyondImp038Stage.piece36Ok_proj
#print axioms BeyondImp038Stage.round38_fun
#print axioms BeyondImp038Stage.round37_fun
#print axioms BeyondImp038Stage.nsRounds38_fun
#print axioms BeyondImp038Stage.rounds37_fun
#print axioms BeyondImp038Stage.loops_same_functional
#print axioms BeyondImp038Stage.cont38Rest_safeOf
#print axioms BeyondImp038Stage.cont38RestSafe_of
#print axioms BeyondImp038Stage.loop38SafeAt_main37Ctx
#print axioms BeyondImp038Stage.cont38Rest_safe_main37Ctx
