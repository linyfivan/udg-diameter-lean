module

public import BeyondImp034ParamAudit
public import BeyondImp033BSmallAudit
import all RealRam
import all BaselineTarget

namespace BeyondImp034Prefix

open BaselineAudit ImproveAudit BeyondImp034Param UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

section Directory

public structure SetupDir34X {w : ℕ} (m : Mem w) (n : ℕ) : Prop extends SetupDir34 m n where
  extra : Dir31Extra m n

public theorem SetupDir34X.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir34X m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir34X m' n :=
  ⟨h.toSetupDir34.of_same s fits,
    h.extra.of_same s (by unfold low74Dir; omega) (by unfold cstackBase; omega)
      (by unfold cstackBase at fits; omega)⟩

public theorem setupDir34_of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir34 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir34 m' n := by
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

end Directory

section Produce

@[expose] public def produceSteps34 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p34Delta n)

public theorem produce74_spec34 {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir34 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p34Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p34Delta n)) L ∧
      BfsReady74 (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p34Delta n)).point m' ∧
      L.B * p34Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps34 n := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := p34t_main_pos main
  have hΔ := p34t_main_clog_le main
  have hΔn := p34Delta_le_self n
  have hΔpos : 0 < p34Delta n := by have := p34t_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p34Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setupDir34_of_produceFrame setup f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p34Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setupDir34_of_produceFrame setup₁ f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p34Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p34Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p34Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p34Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceSteps34
  unfold produceBound74 at mono ⊢
  omega

end Produce

section Body

@[expose, reducible] public noncomputable def main34Ctx {n : ℕ} (point : Input n)
    (L : StaticData74 n) : Section74Context n :=
  Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p34Delta n)

@[expose] public def pr34SmallSteps (n : ℕ) : ℕ :=
  10000 * (10240003 * ((24 * n * Nat.clog 2 (n + 2) / p34Delta n) * bfsSteps74 1 n)) +
    64 * n + 115

public theorem p34Delta_pow_five_le {n : ℕ} (hn : 1 ≤ n) :
    p34Delta n ^ 5 ≤ 24 * n * Nat.clog 2 (n + 2) := by
  have hℓ : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hn24 : 24 * n ≤ 24 * n * Nat.clog 2 (n + 2) := Nat.le_mul_of_pos_right _ hℓ
  have hD := p34Delta_le_self n
  have hpos := p34Delta_pos hn
  rcases Nat.lt_or_ge (p34Delta n) 3 with h3 | h3
  · interval_cases h : p34Delta n
    · norm_num; omega
    · norm_num; omega
  · have lt := p34Delta_pred_pow_lt hn
    obtain ⟨e, he⟩ : ∃ e, e = p34Delta n - 1 := ⟨_, rfl⟩
    have hΔ : p34Delta n = e + 1 := by omega
    rw [← he] at lt
    rw [hΔ]
    have e2 : 2 ≤ e := by omega
    have h1 : e + 1 ≤ e ^ 2 := by nlinarith
    have h2 : (e + 1) ^ 5 ≤ (e ^ 2) ^ 5 := Nat.pow_le_pow_left h1 5
    have h3' : (e ^ 2) ^ 5 = e ^ 10 := by rw [← pow_mul]
    have h4 : e ^ 10 ≤ e ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega

public theorem pf34_small_bridge {n d B : ℕ} (hd : 0 < d)
    (hd5 : d ^ 5 ≤ 24 * n * Nat.clog 2 (n + 2)) (hf : d ^ 14 ≤ 2 ^ 14 * n)
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * d ^ 14 * B ≤
      10240003 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n) := by
  have hF : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  have hBle : B ≤ 24 * n * Nat.clog 2 (n + 2) / d := (Nat.le_div_iff_mul_le hd).mpr hb
  have hd4 : d ^ 4 ≤ 24 * n * Nat.clog 2 (n + 2) / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [← pow_succ]; exact hd5)
  have hnF : n ≤ bfsSteps74 1 n := by
    rw [hF]
    nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]
  have hnlF : n * Nat.clog 2 (n + 2) ≤ bfsSteps74 1 n := by
    rw [hF]
    exact Nat.mul_le_mul (by omega) (by omega)
  generalize 24 * n * Nat.clog 2 (n + 2) / d = Bh at hBle hd4 ⊢
  generalize bfsSteps74 1 n = F at hnF hnlF ⊢
  have t1 : d ^ 4 * n ≤ Bh * F := Nat.mul_le_mul hd4 hnF
  have t2 : B * n * Nat.clog 2 (n + 2) ≤ Bh * F := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hBle hnlF
  have t3 : d ^ 14 * B ≤ 16384 * (Bh * F) :=
    calc d ^ 14 * B ≤ (2 ^ 14 * n) * Bh := Nat.mul_le_mul hf hBle
      _ ≤ (2 ^ 14 * F) * Bh := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnF)
      _ = 16384 * (Bh * F) := by ring
  have e : 2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * d ^ 14 * B =
      2 * (d ^ 4 * n) + B * n * Nat.clog 2 (n + 2) + 625 * (d ^ 14 * B) := by ring
  rw [e]
  generalize d ^ 4 * n = a at t1 ⊢
  generalize B * n * Nat.clog 2 (n + 2) = b at t2 ⊢
  generalize d ^ 14 * B = c at t3 ⊢
  generalize Bh * F = X at t1 t2 t3 ⊢
  omega

public theorem pf34_small_cost_le {n B : ℕ} (main : smallFlag74 n (p34Delta n) = 0)
    (hB : B * p34Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    10000 * (2 * p34Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * p34Delta n ^ 14 * B) +
      64 * n + 115 ≤ pr34SmallSteps n := by
  have hn : 1 ≤ n := p34t_main_pos main
  have hΔpos : 0 < p34Delta n := by have := p34t_main_delta_ge main; omega
  have br := pf34_small_bridge hΔpos (p34Delta_pow_five_le hn) (p34Delta_pow_le n) hB
  unfold pr34SmallSteps
  omega

public structure Main34At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p34Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main34Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main34Ctx point L))
  static : Static74 σ0.memory (main34Ctx point L) L
  ready : BfsReady74 (main34Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main34Ctx point L).E (L.smallEccMax (main34Ctx point L).graph (main34Ctx point L).Δ))
  boundary : L.B * p34Delta n ≤ 24 * n * Nat.clog 2 (n + 2)
  extra : Dir31Extra σ0.memory n

public theorem Main34At.rho_cell {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main34At point σ0 L) :
    Holds σ0.memory dir74Rho (p34Rho n) ∧ (main34Ctx point L).Δ ^ 2 = p34Rho n := by
  have e := p34t_main_rho_eq M.main
  refine ⟨?_, e.symm⟩
  rw [e]
  exact M.static.dirs.rho

public theorem Main34At.sampler {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main34At point σ0 L) :
    0 < n ∧ (main34Ctx point L).Δ ^ 2 ≤ n ∧ 2 * n < 2 ^ wordWidth 96 n ∧
      low74Sampler + 2 ≤ regionBase n .table ∧
      regionBase n .table + table74Len (main34Ctx point L) < 2 ^ wordWidth 96 n ∧
      regionBase n .table + table74Len (main34Ctx point L) ≤ regionBase n .staticData := by
  have le : (main34Ctx point L).Δ ^ 2 ≤ n := p34t_main_sq_le M.main
  exact ⟨p34t_main_pos M.main, le, sampler74_params M.static.paper le⟩

public theorem pr34Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p34Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main74Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main74Body σ c k (.normal σ0 c) ∧ Main34At point σ0 L ∧
        k ≤ produceSteps34 n + pr34SmallSteps n + 16) := by
  have hn : 0 < n := p34t_main_pos main
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
    have f221 : 221 ≤ 2 ^ wordWidth 96 n := by omega
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, f5, hk5⟩ :=
      produce74_spec34 point setup.toSetupDir34 input ready main conn tape c σ hσ
    have extra5 : Dir31Extra σ5.memory n := Dir31Extra.of_frameOn (W := Produce74Frame n)
      setup.extra f5 (fun i l u ↦ by
      unfold Produce74Frame segBase; omega) f221
    have static5' : Static74 σ5.memory (main34Ctx point L) L := static5
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
    have extra6 : Dir31Extra σ6.memory n := extra5.of_same (lo := 211) (hi := 221)
      (fun i hi l u ↦ by
        rw [m6]
        exact cellUpdate_other _ _ hi (by unfold dir74Ans; omega) (by unfold dir74Ans; omega))
      le_rfl le_rfl f221
    have static6 : Static74 σ6.memory (main34Ctx point L) L := by
      rw [m6]; exact static5'.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main34Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main34Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, f7, hk7⟩ :=
      small74_spec_E static6 ready6 ans6 tape c σ6 rfl
    have extra7 : Dir31Extra σ7.memory n := Dir31Extra.of_frameOn (W := smW n) extra6 f7
      (fun i l u ↦ by
      unfold smW segBase; omega) f221
    have cost7 : k7 ≤ pr34SmallSteps n :=
      (hk7.trans (small74_cost_le_bd static6)).trans (pf34_small_cost_le main hB)
    obtain ⟨run8, bern8, f8, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have extra8 := extra7.of_frameOn f8 (fun i l u ↦ by unfold low74Sampler; omega) f221
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main34Ctx point L).Δ ^ 2)
      (table74Len (main34Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB, extra8⟩, ?_⟩
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p34Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main74Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

end Body

section Program

@[expose] public def main34Prefix : Stmt :=
  .seq (setup74Program 128 128)
    (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr34Patch 128) (iteCell dir74N main74Zero main74Geom))))

@[expose] public def main34 (cont : Stmt) : Stmt :=
  .seq main34Prefix (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def setupSteps34 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + setup31ExtraSteps n + pr34PatchSteps n

@[expose] public def prefixSteps34 (n : ℕ) : ℕ :=
  setupSteps34 n + geomSteps74 n + produceSteps34 n + pr34SmallSteps n + 27

@[expose] public def earlySteps34 (n : ℕ) : ℕ :=
  setupSteps34 n + geomSteps74 n +
    (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def lateEarlySteps34 (n : ℕ) : ℕ :=
  setupSteps34 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early34 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
    smallFlag74 n (p34Delta n) ≠ 0 ∨ ¬ (UDG.Spec.unitDiskGraph point).Connected

public theorem main34_flag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p34Delta n) = 0 :=
  p34t_smallFlag_of_threshold hn

public theorem small34_lt_threshold {n : ℕ} (h : smallFlag74 n (p34Delta n) ≠ 0) :
    n < p31tN0 := by
  by_contra hc
  exact h (p34t_smallFlag_of_threshold (not_lt.mp hc))

public theorem early34_iff_of_main {n : ℕ} (point : Input n)
    (main : smallFlag74 n (p34Delta n) = 0) :
    Early34 point ↔ (¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨
      ¬ (UDG.Spec.unitDiskGraph point).Connected) := by
  have h2 := p34t_main_two_le main
  constructor
  · rintro (h | h | h | h)
    · omega
    · exact Or.inl h
    · exact absurd main h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

public theorem setupSteps34_le (n : ℕ) : setupSteps34 n ≤ 1471 * (n + 1) := by
  have h1 := setup74Steps_le n
  have h2 := p31Delta_le_self n
  have h3 := setup31ExtraSteps_le n
  have h4 := pr34PatchSteps_le n
  unfold setupSteps34 patchSteps31
  omega

end Program

section Helpers

private theorem pf34_iteCell_holds {w slot a : ℕ} {x y : Stmt} {σ : Store w} (tape : BitTape)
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

private theorem pf34_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

private theorem pf34_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

private theorem pf34_inputAt_of_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : FrameOn W31Extra m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine pf34_inputAt_of_same h (su31_same_of_frameOn (lo := regionBase n .input)
    (hi := regionBase n .input + 2 * n + 1) f fun i li _ ↦ ?_) (by omega) le_rfl (by omega)
  unfold W31Extra
  omega

private theorem pf34_setupDir34X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir34X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir34X m' n := by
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

private theorem pf34_setupStages {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    ∃ k σq, (∀ {k' : ℕ} {out : Outcome (wordWidth 96 n)},
        Exec tape (iteCell dir74N main74Zero main74Geom) σq 0 k' out →
        Exec tape main34Prefix initial.store 0 (k + k') out) ∧
      SetupDir34X σq.memory n ∧
      InputAt σq.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      k ≤ setupSteps34 n := by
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
    pr34Patch_spec_X (C := 128) (by norm_num) setupX tape 0 σx rfl
  refine ⟨k1 + (kp + (kx + kq)), σq, fun {k' out} h ↦ ?_, ⟨setupQ, extraQ⟩,
    pf34_inputAt_of_patch (pf34_inputAt_of_extra (pf34_inputAt_of_patch input1 frameP) frameX)
      frameQ, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal ep (Exec.seqNormal ex (Exec.seqNormal eq h)))
    rw [show k1 + (kp + (kx + (kq + k'))) = k1 + (kp + (kx + kq)) + k' by omega] at run
    exact run
  · unfold setupSteps34 patchSteps31
    omega

private theorem pf34_not_early {n : ℕ} {point : Input n} (ne : ¬ Early34 point) :
    0 < n ∧ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∧ smallFlag74 n (p34Delta n) = 0 ∧
      (UDG.Spec.unitDiskGraph point).Connected := by
  simp only [Early34, not_or, not_not] at ne
  obtain ⟨h0, ok, main, conn⟩ := ne
  exact ⟨Nat.pos_of_ne_zero h0, ok, main, conn⟩

end Helpers

section Tail

public theorem main34Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early34 point ∧
      ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early34 point ∧ ∃ k σ0 L, Exec tape main74Dict σ c k (.normal σ0 c) ∧
        Main34At point σ0 L ∧
        k ≤ dictSteps74 n + produceSteps34 n + pr34SmallSteps n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir34X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p34Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (p34Delta n) = 0
  · rcases pr34Body_run point m4 setup3 input3 ready3 main tape c with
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
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (p34Delta n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main34Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early34 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early34 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main34At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps34 n + pr34SmallSteps n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf34_setupDir34X_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main34Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
      unfold geomSteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
      unfold geomSteps74
      omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine Or.inl ⟨Or.inr (Or.inl ok), _, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

end Tail

section Prefix

public theorem main34Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early34 point ∧
      ∃ k, Exec tape main34Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps34 n) ∨
    (¬ Early34 point ∧ ∃ k σ0 L, Exec tape main34Prefix initial.store 0 k (.normal σ0 0) ∧
        Main34At point σ0 L ∧ k ≤ prefixSteps34 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf34_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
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
    unfold earlySteps34
    omega
  · rcases main34Geom_run point m2 hn setupQ inputQ tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, glue (nz2 (by omega) e), ?_⟩
      unfold earlySteps34
      omega
    · refine Or.inr ⟨ne, _, σ0, L, glue (nz2 (by omega) e), M, ?_⟩
      unfold prefixSteps34
      omega

public theorem main34Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early34 point ∧ ∀ tape, ∃ k, Exec tape main34Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps34 n) ∨
    (¬ Early34 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main34At point σ0 L ∧ k0 ≤ prefixSteps34 n) := by
  by_cases early : Early34 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main34Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main34Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main34_early {n : ℕ} (cont : Stmt) (point : Input n) {B : ℕ}
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main34Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B) :
    (∀ tape steps, observe (main34 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main34 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main34 cont).toProgram 96 point tape) ∧
      expectedSteps (main34 cont).toProgram 96 n point ≤ B := by
  have full : ∀ tape, ∃ k, Exec tape (main34 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ B := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main34 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (B : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = B := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main34_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main34At point σ0 L)
    (C : (Fin (table74Len (main34Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main34Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main34 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main34 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main34 cont).toProgram 96 point tape) ∧
      expectedSteps (main34 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main34Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
            (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main34Prefix (main34 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main34_mainPath_expected {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main34At point σ0 L)
    (C : (Fin (table74Len (main34Ctx point L)) → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin (table74Len (main34Ctx point L)) → Bool) (tape : BitTape) k final
      cursor, Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix cont final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep cont.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps (main34 cont).toProgram 96 n point ≤
      k0 + (33 * table74Len (main34Ctx point L) + 1) +
        ∑ t : Fin (table74Len (main34Ctx point L)) → Bool,
          (∏ j, bernProb n ((main34Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  have h := expectedSteps_prefix_bernFamily_le init σ0 main34Prefix (main34 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun) C continues
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main34_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early34 point ∧
      (∀ tape steps, observe (main34 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main34 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main34 cont).toProgram 96 point tape) ∧
      expectedSteps (main34 cont).toProgram 96 n point ≤ earlySteps34 n) ∨
    (¬ Early34 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main34Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main34At point σ0 L ∧ k0 ≤ prefixSteps34 n) := by
  rcases main34Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main34_early cont point init runs⟩
  · exact Or.inr h

end Prefix

section EarlyMain

private theorem pf34Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (p34Delta n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir34X σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    pf34_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  obtain ⟨s4, m4, zero4, -⟩ := pf34_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases pr34Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem pf34Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (p34Delta n) = 0) (early : Early34 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := pf34_setupDir34X_of_geomKeys setup frame2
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
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      pf34Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := pf34_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main34Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (p34Delta n) = 0) (early : Early34 point) (tape : BitTape) :
    ∃ k, Exec tape main34Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps34 n := by
  have hn : 0 < n := p34t_main_pos main
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨kq, σq, glue, setupQ, inputQ, hkq⟩ := pf34_setupStages point init tape
  have cellQ : Holds σq.memory dir74N n := setupQ.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := pf34_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cellQ
  obtain ⟨k, e, hk⟩ := pf34Geom_early_main point m2 hn setupQ inputQ main early tape 0
  refine ⟨_, glue (nz2 (by omega) e), ?_⟩
  unfold lateEarlySteps34
  omega

public theorem main34_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (p34Delta n) = 0) (early : Early34 point) :
    expectedSteps (main34 cont).toProgram 96 n point ≤ lateEarlySteps34 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  exact (main34_early cont point init fun tape ↦
    main34Prefix_early_main point init main early tape).2.2.2

end EarlyMain

section Asymptotics

public theorem pf34_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p34Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) ≤ 2 * (p34Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p34Delta n) ^ 14 := by
    have h1 := le_p34Delta_pow n
    have h2 : 1 ≤ p34Delta n ^ 14 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 14 = 16384 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p34Delta n : ℝ)) ^ (14 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p34Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 14)
      ≤ ((2 * (p34Delta n : ℝ)) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p34Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pf34_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p34Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p34Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p34Delta n * p34Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) * (p34Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pf34_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) * (2 * (p34Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) * (p34Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

private theorem pf34_const_nonneg {C ε : ℝ}
    (hC : ∀ n : ℕ, (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (1 + ε)) : 0 ≤ C := by
  have h0 := hC 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
  exact (Nat.cast_nonneg _).trans h0

public theorem pf34_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 := pf34_const_nonneg hC
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pf34_bdCount_rpow_le n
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
      ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 14)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem produceSteps34_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (produceSteps34 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 hε
  have C0 := pf34_const_nonneg hC
  obtain ⟨Cb, Cb0, hCb⟩ := pf34_bdP_asymptotic hε
  refine ⟨140000 * C + 254604 * Cb, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p34Delta n)
  have hreal : (produceSteps34 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p34Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps34
    exact_mod_cast hnat
  have hexp : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hlin : (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    (hC n).trans (mul_le_mul_of_nonneg_left hexp C0)
  have hb := hCb n
  calc (produceSteps34 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε)) +
        254604 * (Cb * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε)) := by linarith
    _ = (140000 * C + 254604 * Cb) * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by ring

public theorem pf34_delta_le_two_Z (n : ℕ) :
    (p34Delta n : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) := by
  have h1 := p34Delta_lt_Y_add_one n
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (n : ℝ) ^ ((1 : ℝ) / 14) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) :=
    Real.rpow_le_rpow n0 (by linarith) (by norm_num)
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 14) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  linarith

public theorem pr34SmallSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (pr34SmallSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  obtain ⟨Cb, Cb0, hCb⟩ := pf34_bdP_asymptotic hε
  refine ⟨102400030000 * Cb + 179, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  rw [Real.rpow_one] at hW
  have hb := hCb n
  unfold pr34SmallSteps
  generalize 24 * n * Nat.clog 2 (n + 2) / p34Delta n = B at hb ⊢
  generalize bfsSteps74 1 n = P at hb ⊢
  generalize ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) = W at hW hb ⊢
  push_cast
  linarith

private theorem pf34_succ_le_bfs (n : ℕ) : n + 1 ≤ bfsSteps74 1 n := by
  unfold bfsSteps74
  nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]

public theorem prefixSteps34_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixSteps34 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  obtain ⟨Cp, Cp0, hCp⟩ := produceSteps34_asymptotic hε
  obtain ⟨Cs, Cs0, hCs⟩ := pr34SmallSteps_asymptotic hε
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨Cp + Cs + 12498 * cL, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : setupSteps34 n + geomSteps74 n + 27 ≤ 12498 * bfsSteps74 1 n := by
    have s := setupSteps34_le n
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    have p := pf34_succ_le_bfs n
    omega
  have hreal : ((setupSteps34 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤ 12498 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast hnat
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  have hprod := hCp n
  have hsmall := hCs n
  have e : (prefixSteps34 n : ℝ) = ((setupSteps34 n + geomSteps74 n + 27 : ℕ) : ℝ) +
      (produceSteps34 n : ℝ) + (pr34SmallSteps n : ℝ) := by
    unfold prefixSteps34; push_cast; ring
  rw [e]
  linarith

public theorem lateEarlySteps34_le (n : ℕ) : lateEarlySteps34 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := setupSteps34_le n
  have p := pf34_succ_le_bfs n
  have e : lateEarlySteps34 n + setup74Steps n = lateEarlySteps74 n + setupSteps34 n := by
    unfold lateEarlySteps34 lateEarlySteps74
    omega
  omega

public theorem lateEarlySteps34_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps34 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := pf34_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hle : (lateEarlySteps34 n : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps34_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  linarith

public theorem earlySteps34_small_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (p34Delta n) ≠ 0 →
      (earlySteps34 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by
  refine ⟨(((Finset.range p31tN0).sup earlySteps34 : ℕ) : ℝ), Nat.cast_nonneg _,
    fun n h ↦ ?_⟩
  have hle : earlySteps34 n ≤ (Finset.range p31tN0).sup earlySteps34 :=
    Finset.le_sup (f := earlySteps34) (Finset.mem_range.mpr (small34_lt_threshold h))
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have W1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) :=
    Real.one_le_rpow x1 (by positivity)
  calc (earlySteps34 n : ℝ) ≤ (((Finset.range p31tN0).sup earlySteps34 : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) W1

public theorem main34_expected_early_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cont : Stmt) (n : ℕ) (point : Input n), Early34 point →
      expectedSteps (main34 cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε)) := by
  obtain ⟨C1, C10, h1⟩ := lateEarlySteps34_asymptotic hε
  obtain ⟨C2, C20, h2⟩ := earlySteps34_small_asymptotic hε
  refine ⟨C1 + C2, by linarith, fun cont n point early ↦ ?_⟩
  have W0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ C1 + C2 →
      ENNReal.ofReal (a * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε)) ≤
        ENNReal.ofReal ((C1 + C2) * ((n : ℝ) + 1) ^ ((27 : ℝ) / 14 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha W0)
  by_cases main : smallFlag74 n (p34Delta n) = 0
  · refine (main34_expected_early_main cont point main early).trans ?_
    refine le_trans ?_ (mono C1 (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  · obtain ⟨initial, init⟩ := initialState_some74 point
    rcases main34_cases cont point init with ⟨-, -, -, -, hE⟩ | ⟨ne, -⟩
    · refine hE.trans (le_trans ?_ (mono C2 (by linarith)))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h2 n main)
    · exact absurd early ne

end Asymptotics

end BeyondImp034Prefix

#print axioms BeyondImp034Prefix.SetupDir34X.of_same
#print axioms BeyondImp034Prefix.setupDir34_of_produceFrame
#print axioms BeyondImp034Prefix.produce74_spec34
#print axioms BeyondImp034Prefix.Main34At.rho_cell
#print axioms BeyondImp034Prefix.Main34At.sampler
#print axioms BeyondImp034Prefix.p34Delta_pow_five_le
#print axioms BeyondImp034Prefix.pf34_small_bridge
#print axioms BeyondImp034Prefix.pf34_small_cost_le
#print axioms BeyondImp034Prefix.pr34Body_run
#print axioms BeyondImp034Prefix.main34_flag_of_threshold
#print axioms BeyondImp034Prefix.small34_lt_threshold
#print axioms BeyondImp034Prefix.early34_iff_of_main
#print axioms BeyondImp034Prefix.setupSteps34_le
#print axioms BeyondImp034Prefix.main34Dict_run
#print axioms BeyondImp034Prefix.main34Geom_run
#print axioms BeyondImp034Prefix.main34Prefix_run
#print axioms BeyondImp034Prefix.main34Prefix_cases
#print axioms BeyondImp034Prefix.main34_early
#print axioms BeyondImp034Prefix.main34_mainPath
#print axioms BeyondImp034Prefix.main34_mainPath_expected
#print axioms BeyondImp034Prefix.main34_cases
#print axioms BeyondImp034Prefix.main34Prefix_early_main
#print axioms BeyondImp034Prefix.main34_expected_early_main
#print axioms BeyondImp034Prefix.pf34_succ_rpow_le_two_mul_delta
#print axioms BeyondImp034Prefix.pf34_bdCount_rpow_le
#print axioms BeyondImp034Prefix.pf34_bdP_asymptotic
#print axioms BeyondImp034Prefix.produceSteps34_asymptotic
#print axioms BeyondImp034Prefix.pf34_delta_le_two_Z
#print axioms BeyondImp034Prefix.pr34SmallSteps_asymptotic
#print axioms BeyondImp034Prefix.prefixSteps34_asymptotic
#print axioms BeyondImp034Prefix.lateEarlySteps34_le
#print axioms BeyondImp034Prefix.lateEarlySteps34_asymptotic
#print axioms BeyondImp034Prefix.earlySteps34_small_asymptotic
#print axioms BeyondImp034Prefix.main34_expected_early_asymptotic
