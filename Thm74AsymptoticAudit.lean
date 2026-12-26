module

public import Main74ContAudit
public import Expect74AsymptoticAudit
import all RealRam
import all BaselineSpec
import all BaselineTarget

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

public theorem initialState_some74 {n : ℕ} (point : Input n) :
    ∃ s, initialState (wordWidth 96 n) point = some s := by
  have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ (Nat.clog 2 (n + 2) + Nat.clog 2 (n + 2)) ≤ 2 ^ wordWidth 96 n :=
    Nat.pow_le_pow_right (by norm_num) (by unfold wordWidth; omega)
  rw [pow_add] at h2
  have h3 : (n + 2) * (n + 2) ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul h1 h1
  have h : 2 * n < 2 ^ wordWidth 96 n := by nlinarith
  unfold initialState
  rw [if_pos h]
  exact ⟨_, rfl⟩

private theorem thm74_iteCell_holds {w slot a : ℕ} {x y : Stmt} {σ : Store w} (tape : BitTape)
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

private theorem thm74_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

private theorem thm74_setupDir74_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir74 m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir74 m' n := by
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

@[expose] public def lateEarlySteps74 (n : ℕ) : ℕ :=
  setup74Steps n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

private theorem main74Dict_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (main : smallFlag74 n (delta74 n) = 0)
    (nc : ¬ (UDG.Spec.unitDiskGraph point).Connected) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ dictSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 3 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir74 σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    thm74_inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (delta74 n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, -⟩ := thm74_iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  rcases main74Body_run point m4 setup3 input3 ready3 main tape c with
      ⟨-, k, e, hk⟩ | ⟨k, σ0, L, e, M, -⟩
  · refine ⟨_, Exec.seqNormal e3 ((zero4 main).1 e), ?_⟩
    unfold dictSteps74
    omega
  · exact absurd M.conn nc

private theorem main74Geom_early_main {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (main : smallFlag74 n (delta74 n) = 0) (early : Early74 point) (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 6 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := thm74_setupDir74_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    thm74_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · have nc : ¬ (UDG.Spec.unitDiskGraph point).Connected := by
      rcases early with h | h | h | h
      · omega
      · exact absurd ok h
      · exact absurd main h
      · exact h
    rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := thm74_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    obtain ⟨k, e, hk⟩ :=
      main74Dict_early_main point m3 hn setup2 input2 ok (keys2 ok) main nc tape c
    refine ⟨_, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
    unfold geomSteps74
    omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := thm74_iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine ⟨_, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main74Prefix_early_main {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (main : smallFlag74 n (delta74 n) = 0) (early : Early74 point) (tape : BitTape) :
    ∃ k, Exec tape main74Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps74 n := by
  have hn : 0 < n := by have := MainPath74.two_le main; omega
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, e1, setup1, input1, -, -, -, -, -, -, hk1⟩ :=
    setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init tape 0
      initial.store rfl
  have cell1 : Holds σ1.memory dir74N n := setup1.dir.1
  obtain ⟨s2, m2, -, nz2⟩ := thm74_iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cell1
  obtain ⟨k, e, hk⟩ := main74Geom_early_main point m2 hn setup1 input1 main early tape 0
  refine ⟨_, Exec.seqNormal e1 (nz2 (by omega) e), ?_⟩
  unfold lateEarlySteps74
  omega

public theorem main74_expected_early_main {n : ℕ} (cont : Stmt) (point : Input n)
    (main : smallFlag74 n (delta74 n) = 0) (early : Early74 point) :
    expectedSteps (main74 cont).toProgram 96 n point ≤ lateEarlySteps74 n := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  have full : ∀ tape, ∃ k, Exec tape (main74 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ lateEarlySteps74 n := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := main74Prefix_early_main point init main early tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main74 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (lateEarlySteps74 n : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = lateEarlySteps74 n := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem geomSteps74_le_bfs (n : ℕ) :
    geomSteps74 n ≤ 11000 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := by
  unfold geomSteps74 dictSteps74
  nlinarith [Nat.zero_le (n * Nat.clog 2 (n + 2)), Nat.zero_le (Nat.clog 2 (n + 2))]

public theorem lateEarlySteps74_le (n : ℕ) : lateEarlySteps74 n ≤ 140000 * bfsSteps74 1 n := by
  have g := geomSteps74_le_bfs n
  have s := setup74Steps_le n
  have b : bfsSteps74 bs74CB n = 126698 * bfsSteps74 1 n := by
    unfold bfsSteps74; rw [bs74CB_eq]; ring
  have gb : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by
    unfold bfsSteps74; ring
  have b1 : n + 1 ≤ bfsSteps74 1 n := by
    rw [← gb]; nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]
  rw [gb] at g
  unfold lateEarlySteps74
  omega

public theorem lateEarlySteps74_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlySteps74 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 : 0 ≤ cL := by
    have h0 := hcL 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  refine ⟨140000 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h1 : (lateEarlySteps74 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlySteps74_le n
  have h2 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 cL0
  have h4 := hcL n
  calc (lateEarlySteps74 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) := h1
    _ ≤ 140000 * (cL * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) := by linarith
    _ = 140000 * cL * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by ring

public theorem small74Steps_real_le {n : ℕ} {Y Q : ℝ} (hY1 : 1 ≤ Y)
    (h18 : Y ^ 18 = (n : ℝ) + 1) (hDY : (delta74 n : ℝ) ≤ Y) (hYD : Y ≤ 2 * (delta74 n : ℝ))
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) :
    (small74Steps n : ℝ) ≤ 6800000 * (Q ^ 2 * Y ^ 35) := by
  have e : small74Steps n = 10000 * (2 * delta74 n ^ 4 * n +
      24 * n * Nat.clog 2 (n + 2) / delta74 n * n * Nat.clog 2 (n + 2) +
      625 * delta74 n ^ 14 * n) + 64 * n + 115 := rfl
  have hB : 24 * n * Nat.clog 2 (n + 2) / delta74 n * delta74 n ≤
      24 * n * Nat.clog 2 (n + 2) := Nat.div_mul_le_self _ _
  generalize 24 * n * Nat.clog 2 (n + 2) / delta74 n = B at e hB
  have hnY : (n : ℝ) ≤ Y ^ 18 := by rw [h18]; linarith
  have hBn := ea74_Bn_le hY1 hnY hYD hℓQ hB
  push_cast at hBn
  rw [e]
  push_cast
  have hD0 : (0 : ℝ) ≤ (delta74 n : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have Y35 : 1 ≤ Y ^ 35 := one_le_pow₀ hY1
  have t1 : (delta74 n : ℝ) ^ 4 * n ≤ Y ^ 35 :=
    calc (delta74 n : ℝ) ^ 4 * n ≤ Y ^ 4 * Y ^ 18 := by gcongr
      _ = Y ^ 22 := by ring
      _ ≤ Y ^ 35 := pow_le_pow_right₀ hY1 (by norm_num)
  have t2 : (delta74 n : ℝ) ^ 14 * n ≤ Y ^ 35 :=
    calc (delta74 n : ℝ) ^ 14 * n ≤ Y ^ 14 * Y ^ 18 := by gcongr
      _ = Y ^ 32 := by ring
      _ ≤ Y ^ 35 := pow_le_pow_right₀ hY1 (by norm_num)
  have t3 : (B : ℝ) * n * (Nat.clog 2 (n + 2) : ℝ) ≤ 48 * (Q ^ 2 * Y ^ 35) :=
    calc (B : ℝ) * n * (Nat.clog 2 (n + 2) : ℝ) ≤ 48 * (Q * Y ^ 35) * Q :=
          mul_le_mul hBn (by linarith) hl0 (by positivity)
      _ = 48 * (Q ^ 2 * Y ^ 35) := by ring
  have t4 : (n : ℝ) ≤ Y ^ 35 := hnY.trans (pow_le_pow_right₀ hY1 (by norm_num))
  have t5 : Y ^ 35 ≤ Q ^ 2 * Y ^ 35 := le_mul_of_one_le_left (by linarith) (by nlinarith)
  nlinarith

public theorem prefixSteps74_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (delta74 n) = 0 →
      (prefixSteps74 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
  obtain ⟨Cp, hCp⟩ := produceSteps_asymptotic hε
  have Cp0 : 0 ≤ Cp := by
    have h0 := hCp 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 (by positivity : 0 < ε / 4)
  have cL0 : 0 ≤ cL := by
    have h0 := hcL 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  have cQ0 : 0 ≤ cL + 1 + 4 / ε := by have : 0 < 4 / ε := by positivity
                                      linarith
  refine ⟨Cp + 7000000 * (cL + 1 + 4 / ε) ^ 4, add_nonneg Cp0 (by positivity), fun n main ↦ ?_⟩
  obtain ⟨h18, hD1, hDY, hYD⟩ := ea74_Y_facts main
  have hQle := ea74_Q_le (ε' := 0) hε le_rfl (by positivity) hcL n
  rw [Real.rpow_zero] at hQle
  have hexp := ea74_exponent n ε
  have P0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (ε / 4) := by positivity
  have lg := Real.log_natCast_nonneg n
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have hQ1' : (1 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 + 1 + Real.log n := by linarith
  have hℓQ' : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 + 1 + Real.log n := by
    linarith
  generalize ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) = Y at h18 hDY hYD hexp
  generalize ((n : ℝ) + 1) ^ (ε / 4) = P at hQle hexp P0
  generalize (Nat.clog 2 (n + 2) : ℝ) + 1 + 1 + Real.log n = Q at hQle hQ1' hℓQ'
  have hprod := hCp n
  generalize ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) = X at hexp hprod ⊢
  have hQ1 := hQ1'
  have hℓQ := hℓQ'
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hY0 : 0 ≤ Y := by linarith
  have Y35 : 1 ≤ Y ^ 35 := one_le_pow₀ hY1
  have Q2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
  have Q2' : Q ≤ Q ^ 2 := by
    calc Q = Q * 1 := by ring
      _ ≤ Q * Q := mul_le_mul_of_nonneg_left hQ1 (by linarith)
      _ = Q ^ 2 := by ring
  have t5 : Y ^ 35 ≤ Q ^ 2 * Y ^ 35 := le_mul_of_one_le_left (by linarith) Q2
  have QY1 : 1 ≤ Q ^ 2 * Y ^ 35 := Y35.trans t5
  have hsmall := small74Steps_real_le hY1 h18 hDY hYD hQ1 hℓQ
  have hsetup : (setup74Steps n : ℝ) ≤ 425 * (Q ^ 2 * Y ^ 35) := by
    have h : (setup74Steps n : ℝ) ≤ 425 * ((n : ℝ) + 1) := by exact_mod_cast setup74Steps_le n
    have h' : (n : ℝ) + 1 ≤ Q ^ 2 * Y ^ 35 := by
      rw [← h18]
      exact (pow_le_pow_right₀ hY1 (by norm_num)).trans t5
    linarith
  have hgeom : (geomSteps74 n : ℝ) ≤ 11000 * (Q ^ 2 * Y ^ 35) := by
    have h : (geomSteps74 n : ℝ) ≤
        11000 * (((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1)) := by
      exact_mod_cast geomSteps74_le_bfs n
    have h' : ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ≤ Q ^ 2 * Y ^ 35 :=
      calc ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ≤ Y ^ 18 * Q :=
            mul_le_mul (le_of_eq h18.symm) hℓQ (by linarith) (by positivity)
        _ ≤ Y ^ 35 * Q ^ 2 :=
            mul_le_mul (pow_le_pow_right₀ hY1 (by norm_num)) Q2' (by linarith) (by positivity)
        _ = Q ^ 2 * Y ^ 35 := by ring
    linarith
  have hQ4 : Q ^ 2 * Y ^ 35 ≤ (cL + 1 + 4 / ε) ^ 4 * X := by
    rw [← hexp]
    calc Q ^ 2 * Y ^ 35 ≤ Q ^ 4 * Y ^ 35 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 (by norm_num)) (by positivity)
      _ ≤ ((cL + 1 + 4 / ε) * P) ^ 4 * Y ^ 35 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hQle 4) (by positivity)
      _ = (cL + 1 + 4 / ε) ^ 4 * (Y ^ 35 * P ^ 4) := by ring
  unfold prefixSteps74
  push_cast
  have hsum : (setup74Steps n : ℝ) + (geomSteps74 n : ℝ) + (produceSteps n : ℝ) +
      (small74Steps n : ℝ) + 27 ≤ Cp * X + 7000000 * (Q ^ 2 * Y ^ 35) := by linarith
  calc (setup74Steps n : ℝ) + (geomSteps74 n : ℝ) + (produceSteps n : ℝ) +
      (small74Steps n : ℝ) + 27 ≤ Cp * X + 7000000 * (Q ^ 2 * Y ^ 35) := hsum
    _ ≤ Cp * X + 7000000 * ((cL + 1 + 4 / ε) ^ 4 * X) := by linarith
    _ = (Cp + 7000000 * (cL + 1 + 4 / ε) ^ 4) * X := by ring

public theorem roundsBound74_nonneg (K : RoundConsts74) (cg : ℕ) {n : ℕ}
    (ctx : Section74Context n) (L : StaticData74 n) : 0 ≤ roundsBound74 K cg ctx L := by
  unfold roundsBound74
  have := legBound74_nonneg n ctx.Δ
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) this) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

private theorem thm74_ennreal_bridge (a b c : ℕ) {R X : ℝ} (hR : 0 ≤ R)
    (h : (a : ℝ) + b + R + c ≤ X) :
    (a : ℝ≥0∞) + (b : ℝ≥0∞) + (ENNReal.ofReal R + (c : ℝ≥0∞)) ≤ ENNReal.ofReal X := by
  have e : (a : ℝ≥0∞) + (b : ℝ≥0∞) + (ENNReal.ofReal R + (c : ℝ≥0∞)) =
      ENNReal.ofReal ((a : ℝ) + b + (R + c)) := by
    rw [ENNReal.ofReal_add (p := (a : ℝ) + b) (q := R + c) (by positivity)
        (add_nonneg hR (Nat.cast_nonneg _)),
      ENNReal.ofReal_add (p := (a : ℝ)) (q := (b : ℝ)) (by positivity) (by positivity),
      ENNReal.ofReal_add (p := R) (q := (c : ℝ)) hR (by positivity)]
    simp
  rw [e]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem thm74_real_combine {k0 pre S N A : ℕ} {R X : ℝ} (hk : k0 ≤ pre)
    (key : (pre : ℝ) + (S : ℝ) + ((3 : ℕ) : ℝ) + ((33 * N + 1 : ℕ) : ℝ) + R +
      ((12100 * (A + 1) : ℕ) : ℝ) ≤ X) :
    (k0 : ℝ) + ((33 * N + 1 : ℕ) : ℝ) + R + ((12100 * (A + 1) + 3 : ℕ) : ℝ) ≤ X := by
  have hk' : (k0 : ℝ) ≤ pre := by exact_mod_cast hk
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  push_cast at key ⊢
  linarith

@[expose] public def prePath74 (n : ℕ) : ℕ :=
  if smallFlag74 n (delta74 n) = 0 then prefixSteps74 n else 0

public theorem main74_expected_mainPath {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, smallFlag74 n (delta74 n) = 0 → ∀ point : Input n,
      expectedSteps (main74 main74Cont).toProgram 96 n point ≤
        ENNReal.ofReal (C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C, C1, Cpos, C1pos, hcont⟩ := main74Cont_mainPath_exists (ε / 4) hε4
  obtain ⟨Cp, Cp0, hCp⟩ := prefixSteps74_asymptotic hε
  have hpre : ∃ Cp' : ℝ, ∀ n : ℕ,
      (prePath74 n : ℝ) ≤ Cp' * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
    refine ⟨Cp, fun n ↦ ?_⟩
    unfold prePath74
    split_ifs with h
    · exact hCp n h
    · rw [Nat.cast_zero]; positivity
  obtain ⟨Cst, hCst⟩ := expect74_asymptotic hε bs74CB 1000 12100 3 Cpos.le C1pos.le prePath74 hpre
  obtain ⟨Ce, Ce0, hCe⟩ := lateEarlySteps74_asymptotic hε
  refine ⟨max Cst Ce, le_max_of_le_right Ce0, fun n main point ↦ ?_⟩
  have hP0 : 0 ≤ ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by positivity
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main74_cases main74Cont point init with ⟨early, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
  · calc expectedSteps (main74 main74Cont).toProgram 96 n point ≤ (lateEarlySteps74 n : ℝ≥0∞) :=
          main74_expected_early_main main74Cont point main early
      _ = ENNReal.ofReal (lateEarlySteps74 n : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          ((hCe n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0))
  · obtain ⟨-, -, -, ex⟩ := hcont point init run M
    have hΔ : 25 ≤ (main74Ctx point L).Δ := MainPath74.delta_ge main
    have hpow : 0 < (n + 1) * (main74Ctx point L).Δ ^ 16 :=
      Nat.mul_pos (Nat.succ_pos n) (pow_pos (by omega) 16)
    have hext : 3 ≤ 3 * (n + 1) * (main74Ctx point L).Δ ^ 16 := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.zero_le 3) hpow
    have key := hCst (ε / 4) hε4.le (by linarith) n main (main74Ctx point L) L 3 rfl rfl
      M.boundary hext
    have hk' : k0 ≤ prePath74 n := by unfold prePath74; rw [if_pos main]; exact hk
    have real := thm74_real_combine hk' key
    have hR := roundsBound74_nonneg (queryConsts74 (bfsSteps74 bs74CB) C C1 (ε / 4) n 1000)
      12100 (main74Ctx point L) L
    have br := thm74_ennreal_bridge k0 (33 * table74Len (main74Ctx point L) + 1)
      (12100 * ((main74Ctx point L).activeRounds + 1) + 3) hR real
    refine ex.trans (le_trans (le_of_eq ?_) (br.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0))))
    push_cast
    rfl

public theorem main74_expected_uniform :
    UniformExpectedBound (expectedSteps (main74 main74Cont).toProgram 96) := by
  unfold UniformExpectedBound
  intro ε hε
  obtain ⟨C, C0, hC⟩ := main74_expected_mainPath hε
  have a0 : (0 : ℝ) ≤ (35 : ℝ) / 18 + ε := by positivity
  refine ⟨(C + 1) * (2 : ℝ) ^ ((35 : ℝ) / 18 + ε), mul_pos (by linarith) (by positivity),
    threshold74N0, fun n hn point ↦ ?_⟩
  have main := smallFlag74_of_threshold hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (by unfold threshold74N0; exact Nat.one_le_two_pow) hn
    exact_mod_cast this
  refine (hC n main point).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) ≤ (2 * (n : ℝ)) ^ ((35 : ℝ) / 18 + ε) :=
    Real.rpow_le_rpow (by positivity) (by linarith) a0
  rw [Real.mul_rpow (by norm_num) (by positivity)] at e1
  have p1 : 0 ≤ (n : ℝ) ^ ((35 : ℝ) / 18 + ε) := by positivity
  have p2 : 0 ≤ (2 : ℝ) ^ ((35 : ℝ) / 18 + ε) := by positivity
  calc C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)
      ≤ C * ((2 : ℝ) ^ ((35 : ℝ) / 18 + ε) * (n : ℝ) ^ ((35 : ℝ) / 18 + ε)) :=
        mul_le_mul_of_nonneg_left e1 C0
    _ ≤ (C + 1) * ((2 : ℝ) ^ ((35 : ℝ) / 18 + ε) * (n : ℝ) ^ ((35 : ℝ) / 18 + ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p2 p1)
    _ = (C + 1) * (2 : ℝ) ^ ((35 : ℝ) / 18 + ε) * (n : ℝ) ^ ((35 : ℝ) / 18 + ε) := by ring

public theorem main74_expected_finite (n : ℕ) (point : Input n) :
    expectedSteps (main74 main74Cont).toProgram 96 n point < ⊤ := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main74_cases main74Cont point init with ⟨-, -, -, -, ex⟩ | ⟨-, k0, σ0, L, run, M, -⟩
  · exact ex.trans_lt (ENNReal.natCast_lt_top _)
  · obtain ⟨C, C1, -, -, hcont⟩ := main74Cont_mainPath_exists 1 one_pos
    obtain ⟨-, -, -, ex⟩ := hcont point init run M
    exact ex.trans_lt (by finiteness)

#print axioms initialState_some74
#print axioms main74Prefix_early_main
#print axioms main74_expected_early_main
#print axioms geomSteps74_le_bfs
#print axioms lateEarlySteps74_le
#print axioms lateEarlySteps74_asymptotic
#print axioms small74Steps_real_le
#print axioms prefixSteps74_asymptotic
#print axioms roundsBound74_nonneg
#print axioms main74_expected_mainPath
#print axioms main74_expected_uniform
#print axioms main74_expected_finite

end BaselineAudit
