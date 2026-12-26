module

public import BeyondImp036ParamAudit
public import BeyondImp035PrefixAudit
import all BeyondImp034PrefixAudit
import all RealRam
import all BaselineTarget

set_option autoImplicit false

namespace BeyondImp036Prefix

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp036Param UDG UDG.Ram UDG.Spec
  MeasureTheory
open BeyondImp035Partition BeyondImp035Small BeyondImp035SmallCost BeyondImp034Prefix
  BeyondImp035Prefix
open scoped ENNReal

section Produce

public theorem setupDir36_of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir36 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir36 m' n := by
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

public theorem produce74_spec36 {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir36 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p36Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main36Ctx point L) L ∧
      BfsReady74 (main36Ctx point L).point m' ∧
      L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n) := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := p36t_main_pos main
  have hΔ := p36t_main_clog_le main
  have hΔn := p36Delta_le_self n
  have hΔpos : 0 < p36Delta n := by have := p36t_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p36Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setupDir36_of_produceFrame setup f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p36Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setupDir36_of_produceFrame setup₁ f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p36Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p36Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p36Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p36Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceBound74 at mono ⊢
  omega

@[expose] public def produceSteps36 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)

public theorem produceSteps36_eq (n : ℕ) :
    produceSteps36 n = produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n) := rfl

public theorem produce74_spec36_steps {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir36 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p36Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p36Delta n)) L ∧
      BfsReady74 (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p36Delta n)).point m' ∧
      L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps36 n :=
  produce74_spec36 point setup input ready main conn

end Produce

section Body

@[expose] public def pr36SmallPattern (n : ℕ) : ℕ := 625 * p36Delta n ^ 9 * n

@[expose] public def pr36SmallTotal (n B : ℕ) : ℕ :=
  10000 * (2 * p36Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) + pr36SmallPattern n) +
    108 * n + 115

@[expose] public def pr36SmallSteps (n : ℕ) : ℕ := pr35SmallStepsOf (p36Delta n) n

public theorem pr36SmallTotal_eq (n B : ℕ) :
    pr36SmallTotal n B = 10000 * (2 * p36Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) +
      625 * p36Delta n ^ 9 * n) + 108 * n + 115 := rfl

public theorem pf36_small_total_le {n B : ℕ} (main : smallFlag74 n (p36Delta n) = 0)
    (hB : B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    pr36SmallTotal n B ≤ pr36SmallSteps n := by
  have hΔpos : 0 < p36Delta n := by have := p36t_main_delta_ge main; omega
  exact pf35_small_cost_le hΔpos (p36t_main_pow_ten_le main) hB

public theorem pr36SmallPattern_le_total (n B : ℕ) :
    10000 * pr36SmallPattern n ≤ pr36SmallTotal n B := by
  unfold pr36SmallTotal
  generalize pr36SmallPattern n = P
  generalize 2 * p36Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) = Q
  rw [Nat.mul_add]
  omega

public theorem small36_spec_main {n : ℕ} {point : Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (main : smallFlag74 n (p36Delta n) = 0)
    (h : Static74 m (main36Ctx point L) L) (rdy : BfsReady74 (main36Ctx point L).point m)
    (hB : L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2))
    (c208 : Holds m dir74Ans (main36Ctx point L).E) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max (main36Ctx point L).E
        (smallEccMax35 L (main36Ctx point L).graph (main36Ctx point L).Δ)) ∧
      Static74 m' (main36Ctx point L) L ∧ BfsReady74 (main36Ctx point L).point m' ∧
      FrameOn (smW n) m m' ∧ c ≤ pr36SmallTotal n L.B ∧ c ≤ pr36SmallSteps n :=
  MemSpec.mono (small35_spec_E h rdy (p36Delta_le_self n) c208) fun _ _ ⟨a, s, r, f, k⟩ ↦
    have kt : _ ≤ pr36SmallTotal n L.B := k.trans (small35_cost_le h)
    ⟨a, s, r, f, kt, kt.trans (pf36_small_total_le main hB)⟩

public structure Main36At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p36Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main36Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main36Ctx point L))
  static : Static74 σ0.memory (main36Ctx point L) L
  ready : BfsReady74 (main36Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main36Ctx point L).E (smallEccMax35 L (main36Ctx point L).graph (main36Ctx point L).Δ))
  boundary : L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2)
  extra : Dir31Extra σ0.memory n

public theorem Main36At.rho_cell {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main36At point σ0 L) :
    Holds σ0.memory dir74Rho (p36Rho n) ∧ (main36Ctx point L).Δ ^ 2 = p36Rho n := by
  have e := p36t_main_rho_eq M.main
  refine ⟨?_, e.symm⟩
  rw [e]
  exact M.static.dirs.rho

public theorem Main36At.sampler {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main36At point σ0 L) :
    0 < n ∧ (main36Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main36Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main36Ctx point L) ≤ regionBase n .staticData := by
  have le : (main36Ctx point L).Δ ^ 2 ≤ n := p36t_main_sq_le M.main
  exact ⟨p36t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem Main36At.driver {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main36At point σ0 L) :
    32 ≤ n ∧ (main36Ctx point L).Δ ^ 2 ≤ n ∧ 25 ≤ (main36Ctx point L).Δ ∧
      24 * Nat.clog 2 (n + 2) < (main36Ctx point L).Δ := by
  have h := p36t_main_n_gt_pow M.main
  have : (32 : ℕ) ≤ 24 ^ 10 := by norm_num
  exact ⟨by omega, p36t_main_sq_le M.main, p36t_main_delta_ge M.main, p36t_main_clog_lt M.main⟩

public theorem Main36At.ans_le {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main36At point σ0 L) :
    max (main36Ctx point L).E (smallEccMax35 L (main36Ctx point L).graph (main36Ctx point L).Δ)
        ≤ n ∧
      max (main36Ctx point L).E
          (smallEccMax35 L (main36Ctx point L).graph (main36Ctx point L).Δ) <
        2 ^ wordWidth 96 n := by
  have h := (main35_ans_le M.static).1
  have fit := segments_fit n
  have low := low_le_seg n
  exact ⟨h, by omega⟩

public theorem pr36Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p36Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main35Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main35Body σ c k (.normal σ0 c) ∧ Main36At point σ0 L ∧
        k ≤ produceSteps36 n + pr36SmallSteps n + 16) := by
  have hn : 0 < n := p36t_main_pos main
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
    have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
      produce74_spec36_steps point setup.toSetupDir36 input ready main conn tape c σ hσ
    have extra5 : Dir31Extra σ5.memory n := Dir31Extra.of_frameOn (W := Produce74Frame n)
      setup.extra f5 (fun i l u ↦ by
      unfold Produce74Frame segBase; omega) f221
    have static5' : Static74 σ5.memory (main36Ctx point L) L := static5
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
    have extra6 : Dir31Extra σ6.memory n := extra5.of_same (lo := 211) (hi := 221)
      (fun i hi l u ↦ by
        rw [m6]
        exact cellUpdate_other _ _ hi (by unfold dir74Ans; omega) (by unfold dir74Ans; omega))
      le_rfl le_rfl f221
    have static6 : Static74 σ6.memory (main36Ctx point L) L := by
      rw [m6]; exact static5'.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main36Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main36Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    have hΔpos : 0 < p36Delta n := by have := p36t_main_delta_ge main; omega
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
      small35_spec_steps static6 ready6 (p36Delta_le_self n) hΔpos (p36t_main_pow_ten_le main)
        hB ans6 tape c σ6 rfl
    have extra7 : Dir31Extra σ7.memory n := Dir31Extra.of_frameOn (W := smW n) extra6 f7
      (fun i l u ↦ by
      unfold smW segBase; omega) f221
    have cost7 : k7 ≤ pr36SmallSteps n := hk7
    obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main36Ctx point L).Δ ^ 2)
      (table74Len (main36Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB, extra8⟩, ?_⟩
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p36Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main35Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

end Body

section Program

@[expose] public def main36Prefix : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr36Patch 128) (iteCell dir74N main74Zero main35Geom))))

@[expose] public def main36 (cont : Stmt) : Stmt :=
  .seq main36Prefix (.seq (bernFamilyProgram low74Sampler) cont)

public theorem main36Prefix_eq :
    main36Prefix = .seq (setup74Program 128 128) (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr36Patch 128) (iteCell dir74N main74Zero main35Geom)))) ∧
    main35Prefix = .seq (setup74Program 128 128) (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr35Patch 128) (iteCell dir74N main74Zero main35Geom)))) :=
  ⟨rfl, rfl⟩

@[expose] public def setupSteps36 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + setup31ExtraSteps n + pr36PatchSteps n

@[expose] public def prefixSteps36 (n : ℕ) : ℕ :=
  setupSteps36 n + geomSteps74 n + produceSteps36 n + pr36SmallSteps n + 27

@[expose] public def earlySteps36 (n : ℕ) : ℕ :=
  setupSteps36 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def lateEarlySteps36 (n : ℕ) : ℕ :=
  setupSteps36 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early36 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p36Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

public theorem main36_flag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p36Delta n) = 0 :=
  p36t_smallFlag_of_threshold (p36tN0_le_p31tN0.trans hn)

public theorem small36_lt_threshold {n : ℕ} (h : smallFlag74 n (p36Delta n) ≠ 0) :
    n < p31tN0 := by
  by_contra hc
  exact h (main36_flag_of_threshold (not_lt.mp hc))

public theorem small36_lt_p36tN0 {n : ℕ} (h : smallFlag74 n (p36Delta n) ≠ 0) :
    n < p36tN0 := by
  by_contra hc
  exact h (p36t_smallFlag_of_threshold (not_lt.mp hc))

public theorem early36_iff_of_main {n : ℕ} (point : Input n)
    (main : smallFlag74 n (p36Delta n) = 0) :
    Early36 point ↔ (¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
      ¬ (UDG.Spec.unitDiskGraph point).Connected) := by
  have h2 := p36t_main_two_le main
  constructor
  · rintro (h | h | h | h)
    · omega
    · exact Or.inl h
    · exact absurd main h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

public theorem setupSteps36_le (n : ℕ) : setupSteps36 n ≤ 1471 * (n + 1) := by
  have h1 := setup74Steps_le n
  have h2 := p31Delta_le_self n
  have h3 := setup31ExtraSteps_le n
  have h4 := pr36PatchSteps_le n
  unfold setupSteps36 patchSteps31
  omega

end Program

section Helpers

private theorem pf36_setupDir36X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir36X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir36X m' n := by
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

private theorem pf36_setupStages {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k σq, (∀ {k' : ℕ} {out : Outcome (wordWidth 96 n)},
        Exec tape (iteCell dir74N main74Zero main35Geom) σq 0 k' out →
        Exec tape main36Prefix initial.store 0 (k + k') out) ∧
      SetupDir36X σq.memory n ∧
      InputAt σq.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k ≤ setupSteps36 n := by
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
    pr36Patch_spec_X (C := 128) (by norm_num) setupX tape 0 σx rfl
  refine ⟨k1 + (kp + (kx + kq)), σq, fun {k' out} h ↦ ?_, ⟨setupQ, extraQ⟩,
    pf34_inputAt_of_patch (pf34_inputAt_of_extra (pf34_inputAt_of_patch input1 frameP) frameX)
      frameQ, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (Exec.seqNormal eq h)))
    rw [show k1 + (kp + (kx + (kq + k'))) = k1 + (kp + (kx + kq)) + k' by omega] at run
    exact run
  · unfold setupSteps36 patchSteps31
    omega

private theorem pf36_not_early {n : ℕ} {point : Input n} (ne : ¬ Early36 point) :
    0 < n ∧ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∧ smallFlag74 n (p36Delta n) = 0 ∧
      (UDG.Spec.unitDiskGraph point).Connected := by
  simp only [Early36, not_or, not_not] at ne
  obtain ⟨h0, ok, main, conn⟩ := ne
  exact ⟨Nat.pos_of_ne_zero h0, ok, main, conn⟩

end Helpers

section Tail

public theorem main36Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early36 point ∧
      ∃ k, Exec tape main35Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early36 point ∧ ∃ k σ0 L, Exec tape main35Dict σ c k (.normal σ0 c) ∧
        Main36At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps36 n + pr36SmallSteps n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir36X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p36Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main35Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p36Delta n) = 0
  · rcases pr36Body_run point m4 setup3 input3 ready3 main tape c with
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
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p36Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main36Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early36 point ∧
      ∃ k, Exec tape main35Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early36 point ∧ ∃ k σ0 L, Exec tape main35Geom σ c k (.normal σ0 c) ∧
        Main36At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps36 n + pr36SmallSteps n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf36_setupDir36X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main35Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main36Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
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

public theorem main36Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early36 point ∧
      ∃ k, Exec tape main36Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps36 n) ∨
    (¬ Early36 point ∧ ∃ k σ0 L, Exec tape main36Prefix initial.store 0 k (.normal σ0 0) ∧
        Main36At point σ0 L ∧ k ≤ prefixSteps36 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf36_setupStages point init tape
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
    unfold earlySteps36
    omega
  · rcases main36Geom_run point m2 hn setupQ inputQ tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, glue (nz2 (by omega) e), ?_⟩
      unfold earlySteps36
      omega
    · refine Or.inr ⟨ne, _, σ0, L, glue (nz2 (by omega) e), M, ?_⟩
      unfold prefixSteps36
      omega

public theorem main36Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early36 point ∧ ∀ tape, ∃ k, Exec tape main36Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps36 n) ∨
    (¬ Early36 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main36Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main36At point σ0 L ∧ k0 ≤ prefixSteps36 n) := by
  by_cases early : Early36 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main36Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main36Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main36_early {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main36Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main36 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main36 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main36 cont).toProgram 96 point tape) ∧
      expectedSteps (main36 cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main36 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main36 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main36_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main36Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main36At point σ0 L)
    (C : (Fin (table74Len (main36Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main36Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main36 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main36 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main36 cont).toProgram 96 point tape) ∧
      expectedSteps (main36 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main36Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main36Ctx point L)) → Bool,
            (∏ j, bernProb n ((main36Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main36Prefix (main36 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main36_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main36Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main36At point σ0 L)
    (C : (Fin (table74Len (main36Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main36Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main36 cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main36Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main36Ctx point L)) → Bool,
          (∏ j, bernProb n ((main36Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 main36Prefix (main36 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C continues
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main36_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early36 point ∧
      (∀ tape steps, observe (main36 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main36 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main36 cont).toProgram 96 point tape) ∧
      expectedSteps (main36 cont).toProgram 96 n point ≤ earlySteps36 n) ∨
    (¬ Early36 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main36Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main36At point σ0 L ∧ k0 ≤ prefixSteps36 n) := by
  rcases main36Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main36_early cont point init runs⟩
  · exact Or.inr h

end Prefix

section EarlyMain

private theorem pf36Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p36Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main35Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir36X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main35Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr36Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf36Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p36Delta n) = 0) (early : Early36 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main35Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf36_setupDir36X_of_geomKeys setup frame2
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
      pf36Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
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

public theorem main36Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p36Delta n) = 0) (early : Early36 point) (tape : BitTape) :
    ∃ k, Exec tape main36Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps36 n := by
  have hn : 0 < n := p36t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf36_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main35Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  obtain ⟨k, e, hk⟩ := pf36Geom_early_main point m2 hn setupQ inputQ main early tape 0
  refine ⟨_, glue (nz2 (by omega) e), ?_⟩
  unfold lateEarlySteps36
  omega

public theorem main36_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p36Delta n) = 0) (early : Early36 point) :
    expectedSteps (main36 cont).toProgram 96 n point ≤ lateEarlySteps36 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main36_early cont point init fun tape ↦
    main36Prefix_early_main point init main early tape).2.2.2

end EarlyMain

section Asymptotics

public theorem pf36_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p36Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤ 2 * (p36Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p36Delta n) ^ 10 := by
    have h1 := le_p36Delta_pow n
    have h2 : 1 ≤ p36Delta n ^ 10 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 10 = 1024 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p36Delta n : ℝ)) ^ (10 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p36Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)
      ≤ ((2 * (p36Delta n : ℝ)) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p36Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pf36_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p36Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p36Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p36Delta n * p36Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (p36Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pf36_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (2 * (p36Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (p36Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem pf36_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 := pf34_const_nonneg hC
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pf36_bdCount_rpow_le n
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
      ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem produceSteps36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (produceSteps36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 hε
  have C0 := pf34_const_nonneg hC
  obtain ⟨Cb, Cb0, hCb⟩ := pf36_bdP_asymptotic hε
  refine ⟨140000 * C + 254604 * Cb, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)
  have hreal : (produceSteps36 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps36
    exact_mod_cast hnat
  have hexp : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hlin : (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hC n).trans (mul_le_mul_of_nonneg_left hexp C0)
  have hb := hCb n
  calc (produceSteps36 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) +
        254604 * (Cb * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) := by linarith
    _ = (140000 * C + 254604 * Cb) * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by ring

public theorem pf36_delta_le_two_Z (n : ℕ) :
    (p36Delta n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) := by
  have h1 := p36Delta_lt_Y_add_one n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow n0 (by linarith) (by norm_num)
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  linarith

public theorem pr36SmallSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (pr36SmallSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cb, Cb0, hCb⟩ := pf36_bdP_asymptotic hε
  refine ⟨6280000 * Cb + 223, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  rw [Real.rpow_one] at hW
  have hb := hCb n
  unfold pr36SmallSteps pr35SmallStepsOf
  generalize 24 * n * Nat.clog 2 (n + 2) / p36Delta n = B at hb ⊢
  generalize bfsSteps74 1 n = P at hb ⊢
  generalize ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) = W at hW hb ⊢
  push_cast
  linarith

public theorem pr36SmallPattern_asymptotic (n : ℕ) :
    (pr36SmallPattern n : ℝ) ≤ 320000 * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10) := by
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have d0 : (0 : ℝ) ≤ (p36Delta n : ℝ) := Nat.cast_nonneg _
  have h9 : (p36Delta n : ℝ) ^ 9 ≤ (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)) ^ 9 :=
    pow_le_pow_left₀ d0 (pf36_delta_le_two_Z n) 9
  have hz : (2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)) ^ 9 =
      512 * ((n : ℝ) + 1) ^ ((9 : ℝ) / 10) := by
    rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ ((1 : ℝ) / 10)) 9,
      ← Real.rpow_mul x0.le]
    norm_num
  have hs : ((n : ℝ) + 1) ^ ((19 : ℝ) / 10) = ((n : ℝ) + 1) ^ ((9 : ℝ) / 10) * ((n : ℝ) + 1) := by
    rw [show (19 : ℝ) / 10 = 9 / 10 + 1 by norm_num, Real.rpow_add x0, Real.rpow_one]
  have h9' := h9.trans hz.le
  have n1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  unfold pr36SmallPattern
  push_cast
  calc 625 * (p36Delta n : ℝ) ^ 9 * (n : ℝ)
      ≤ 625 * (512 * ((n : ℝ) + 1) ^ ((9 : ℝ) / 10)) * ((n : ℝ) + 1) := by gcongr
    _ = 320000 * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10) := by rw [hs]; ring

public theorem pr36SmallPattern_le_pow19 (n : ℕ) :
    (pr36SmallPattern n : ℝ) ≤ 320000 * (n : ℝ) ^ ((19 : ℝ) / 10) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    unfold pr36SmallPattern
    simp
  · have hY := p36Delta_le_two_Y (n := n) hn
    have h10 := p36_Y_pow n
    have h19 := p36_Y_pow19 n
    have d0 : (0 : ℝ) ≤ (p36Delta n : ℝ) := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    unfold pr36SmallPattern
    push_cast
    calc 625 * (p36Delta n : ℝ) ^ 9 * (n : ℝ)
        ≤ 625 * (2 * (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 9 * (n : ℝ) := by gcongr
      _ = 320000 * (((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 9 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 10) := by
          rw [h10]; ring
      _ = 320000 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 19 := by ring
      _ = 320000 * (n : ℝ) ^ ((19 : ℝ) / 10) := by rw [h19]

public theorem prefixSteps36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixSteps36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cp, Cp0, hCp⟩ := produceSteps36_asymptotic hε
  obtain ⟨Cs, Cs0, hCs⟩ := pr36SmallSteps_asymptotic hε
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨Cp + Cs + 12498 * cL, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : setupSteps36 n + geomSteps74 n + 27 ≤ 12498 * bfsSteps74 1 n := by
    have s := setupSteps36_le n
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    have p := pf34_succ_le_bfs n
    omega
  have hreal : ((setupSteps36 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤ 12498 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast hnat
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  have hprod := hCp n
  have hsmall := hCs n
  have e : (prefixSteps36 n : ℝ) = ((setupSteps36 n + geomSteps74 n + 27 : ℕ) : ℝ) +
      (produceSteps36 n : ℝ) + (pr36SmallSteps n : ℝ) := by
    unfold prefixSteps36; push_cast; ring
  rw [e]
  linarith

public theorem lateEarlySteps36_le (n : ℕ) : lateEarlySteps36 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := setupSteps36_le n
  have p := pf34_succ_le_bfs n
  have e : lateEarlySteps36 n + setup74Steps n = lateEarlySteps74 n + setupSteps36 n := by
    unfold lateEarlySteps36 lateEarlySteps74
    omega
  omega

public theorem lateEarlySteps36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hle : (lateEarlySteps36 n : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps36_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  linarith

public theorem earlySteps36_small_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (p36Delta n) ≠ 0 →
      (earlySteps36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  refine ⟨(((Finset.range p31tN0).sup earlySteps36 : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n h ↦ ?_⟩
  have hle : earlySteps36 n ≤ (Finset.range p31tN0).sup earlySteps36 :=
    Finset.le_sup (f := earlySteps36) (Finset.mem_range.mpr (small36_lt_threshold h))
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have W1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.one_le_rpow x1 (by positivity)
  calc (earlySteps36 n : ℝ) ≤ (((Finset.range p31tN0).sup earlySteps36 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) W1

public theorem main36_expected_early_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cont : Stmt) (n : ℕ) (point : Input n), Early36 point →
      expectedSteps (main36 cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) := by
  obtain ⟨C1, C10, h1⟩ := lateEarlySteps36_asymptotic hε
  obtain ⟨C2, C20, h2⟩ := earlySteps36_small_asymptotic hε
  refine ⟨C1 + C2, by linarith, fun cont n point early ↦ ?_⟩
  have W0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ C1 + C2 →
      ENNReal.ofReal (a * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) ≤
        ENNReal.ofReal ((C1 + C2) * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha W0)
  by_cases main : smallFlag74 n (p36Delta n) = 0
  · refine (main36_expected_early_main cont point main early).trans ?_
    refine le_trans ?_ (mono C1 (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  · obtain ⟨initial, init⟩ := initialState_some74 point
    rcases main36_cases cont point init with ⟨-, -, -, -, hE⟩ | ⟨ne, -⟩
    · refine hE.trans (le_trans ?_ (mono C2 (by linarith)))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h2 n main)
    · exact absurd early ne

end Asymptotics

end BeyondImp036Prefix

#print axioms BeyondImp036Prefix.setupDir36_of_produceFrame
#print axioms BeyondImp036Prefix.produce74_spec36
#print axioms BeyondImp036Prefix.produceSteps36_eq
#print axioms BeyondImp036Prefix.produce74_spec36_steps
#print axioms BeyondImp036Prefix.pr36SmallTotal_eq
#print axioms BeyondImp036Prefix.pf36_small_total_le
#print axioms BeyondImp036Prefix.pr36SmallPattern_le_total
#print axioms BeyondImp036Prefix.small36_spec_main
#print axioms BeyondImp036Prefix.Main36At.rho_cell
#print axioms BeyondImp036Prefix.Main36At.sampler
#print axioms BeyondImp036Prefix.Main36At.driver
#print axioms BeyondImp036Prefix.Main36At.ans_le
#print axioms BeyondImp036Prefix.pr36Body_run
#print axioms BeyondImp036Prefix.main36Prefix_eq
#print axioms BeyondImp036Prefix.main36_flag_of_threshold
#print axioms BeyondImp036Prefix.small36_lt_threshold
#print axioms BeyondImp036Prefix.small36_lt_p36tN0
#print axioms BeyondImp036Prefix.early36_iff_of_main
#print axioms BeyondImp036Prefix.setupSteps36_le
#print axioms BeyondImp036Prefix.main36Dict_run
#print axioms BeyondImp036Prefix.main36Geom_run
#print axioms BeyondImp036Prefix.main36Prefix_run
#print axioms BeyondImp036Prefix.main36Prefix_cases
#print axioms BeyondImp036Prefix.main36_early
#print axioms BeyondImp036Prefix.main36_mainPath
#print axioms BeyondImp036Prefix.main36_mainPath_expected
#print axioms BeyondImp036Prefix.main36_cases
#print axioms BeyondImp036Prefix.main36Prefix_early_main
#print axioms BeyondImp036Prefix.main36_expected_early_main
#print axioms BeyondImp036Prefix.pf36_succ_rpow_le_two_mul_delta
#print axioms BeyondImp036Prefix.pf36_bdCount_rpow_le
#print axioms BeyondImp036Prefix.pf36_bdP_asymptotic
#print axioms BeyondImp036Prefix.produceSteps36_asymptotic
#print axioms BeyondImp036Prefix.pf36_delta_le_two_Z
#print axioms BeyondImp036Prefix.pr36SmallSteps_asymptotic
#print axioms BeyondImp036Prefix.pr36SmallPattern_asymptotic
#print axioms BeyondImp036Prefix.pr36SmallPattern_le_pow19
#print axioms BeyondImp036Prefix.prefixSteps36_asymptotic
#print axioms BeyondImp036Prefix.lateEarlySteps36_le
#print axioms BeyondImp036Prefix.lateEarlySteps36_asymptotic
#print axioms BeyondImp036Prefix.earlySteps36_small_asymptotic
#print axioms BeyondImp036Prefix.main36_expected_early_asymptotic
