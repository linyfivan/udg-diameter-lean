module

public import Produce74AssembleAudit
public import Geom74DictAudit
public import Small74LoopAudit
public import Sampler74PrologueAudit
public import SmallN74AllPairsAudit
public import Total74Audit
public import Bfs74SeedsAudit
import all RealRam
import all BaselineTarget

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def main74Zero : Stmt := .seq (loadRankArcControl 1 7 dir74N) (.ret 1)

@[expose] public def main74Body : Stmt :=
  .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small74 sampler74Prologue))

@[expose] public def main74Dict : Stmt :=
  .seq (geomDictProg74 128) (iteCell dir74Small main74Body (allPairs74 bfs74))

@[expose] public def main74Geom : Stmt :=
  .seq (geomKeys74 128) (iteCell dir74Disc main74Dict .retInf)

@[expose] public def main74Prefix : Stmt :=
  .seq (setup74Program 128 128) (iteCell dir74N main74Zero main74Geom)

@[expose] public def main74 (cont : Stmt) : Stmt :=
  .seq main74Prefix (.seq (bernFamilyProgram low74Sampler) cont)

@[expose] public def dictSteps74 (n : ℕ) : ℕ :=
  229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 10000 * (n + 1)

@[expose] public def geomSteps74 (n : ℕ) : ℕ := 145 * (n + 1) + dictSteps74 n

@[expose] public def small74Steps (n : ℕ) : ℕ :=
  10000 * (2 * delta74 n ^ 4 * n +
    24 * n * Nat.clog 2 (n + 2) / delta74 n * n * Nat.clog 2 (n + 2) +
    625 * delta74 n ^ 14 * n) + 64 * n + 115

@[expose] public def prefixSteps74 (n : ℕ) : ℕ :=
  setup74Steps n + geomSteps74 n + produceSteps n + small74Steps n + 27

@[expose] public def earlySteps74 (n : ℕ) : ℕ :=
  setup74Steps n + geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
    (bfsSteps74 bs74CB n + 87 * n + 74) + 9

@[expose] public def Early74 {n : ℕ} (point : Input n) : Prop :=
  n = 0 ∨ ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v)) ∨ smallFlag74 n (delta74 n) ≠ 0 ∨
    ¬ (UDG.Spec.unitDiskGraph point).Connected

@[expose, reducible] public noncomputable def main74Ctx {n : ℕ} (point : Input n)
    (L : StaticData74 n) : Section74Context n :=
  Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (delta74 n)

public structure Main74At {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n))
    (L : StaticData74 n) : Prop where
  main : smallFlag74 n (delta74 n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((main74Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (main74Ctx point L))
  static : Static74 σ0.memory (main74Ctx point L) L
  ready : BfsReady74 (main74Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (main74Ctx point L).E (L.smallEccMax (main74Ctx point L).graph (main74Ctx point L).Δ))
  boundary : L.B * delta74 n ≤ 24 * n * Nat.clog 2 (n + 2)

private theorem iteCell_holds {w slot a : ℕ} {x y : Stmt} {σ : Store w} (tape : BitTape) (c : ℕ)
    (fits : slot < 2 ^ w) (afits : a < 2 ^ w) (cell : Holds σ.memory slot a) :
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

private theorem inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

private theorem setupDir74_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

public theorem main74Body_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (delta74 n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main74Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main74Body σ c k (.normal σ0 c) ∧ Main74At point σ0 L ∧
        k ≤ produceSteps n + small74Steps n + 16) := by
  have hn : 0 < n := by have := MainPath74.two_le main; omega
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, -, bB, -⟩ := static74_bases n
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, -, hk5⟩ :=
      produce74_spec point setup input ready main conn tape c σ hσ
    have static5' : Static74 σ5.memory (main74Ctx point L) L := static5
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
    have static6 : Static74 σ6.memory (main74Ctx point L) L := by
      rw [m6]; exact static5'.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (main74Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (main74Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, -, hk7⟩ :=
      small74_spec_E static6 ready6 ans6 tape c σ6 rfl
    have cost7 : k7 ≤ 10000 * (2 * delta74 n ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        625 * delta74 n ^ 14 * n) + 64 * n + 115 := hk7.trans (small74_cost_le static6)
    obtain ⟨run8, bern8, -, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have hΔpos : 0 < delta74 n := by have := MainPath74.delta_ge main; omega
    have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / delta74 n :=
      (Nat.le_div_iff_mul_le hΔpos).mpr hB
    have hBm : L.B * n * Nat.clog 2 (n + 2) ≤
        24 * n * Nat.clog 2 (n + 2) / delta74 n * n * Nat.clog 2 (n + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBs)
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((main74Ctx point L).Δ ^ 2)
      (table74Len (main74Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB⟩, ?_⟩
    unfold small74Steps
    generalize 24 * n * Nat.clog 2 (n + 2) / delta74 n * n * Nat.clog 2 (n + 2) = X at hBm ⊢
    generalize L.B * n * Nat.clog 2 (n + 2) = Y at hBm cost7
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (delta74 n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main74Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

public theorem main74Dict_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v))
    (tape : BitTape) (c : ℕ) :
    (Early74 point ∧
      ∃ k, Exec tape main74Dict σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ dictSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 3) ∨
    (¬ Early74 point ∧ ∃ k σ0 L, Exec tape main74Dict σ c k (.normal σ0 c) ∧
        Main74At point σ0 L ∧ k ≤ dictSteps74 n + produceSteps n + small74Steps n + 20) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k3, σ3, e3, ready3, frame3, hk3⟩ :=
    geomDictProg74_spec (C := 128) hn (by norm_num) setup.dir ok keys tape c σ hσ
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir74 σ3.memory n := setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt σ3.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    inputAt_of_same input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (delta74 n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  obtain ⟨s4, m4, zero4, nz4⟩ := iteCell_holds (slot := dir74Small)
    (x := main74Body) (y := allPairs74 bfs74) tape c
    (by unfold dir74Small; omega) (by omega) setup3.small
  by_cases main : smallFlag74 n (delta74 n) = 0
  · rcases main74Body_run point m4 setup3 input3 ready3 main tape c with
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
    obtain ⟨k, e, hk⟩ := allPairs74_exactDiameter bfs74_seeds point 0 (delta74 n) setup3.dir
      input3 ready3 tape c s4 m4
    refine ⟨Or.inr (Or.inr (Or.inl main)), _, Exec.seqNormal e3 (nz4 main e), ?_⟩
    unfold dictSteps74
    omega

public theorem main74Geom_run {n : ℕ} (point : Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (hn : 0 < n) (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (tape : BitTape) (c : ℕ) :
    (Early74 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early74 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main74At point σ0 L ∧ k ≤ geomSteps74 n + produceSteps n + small74Steps n + 24) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k2, σ2, e2, flag2, keys2, frame2, hk2⟩ :=
    geomKeys74_spec_word (C := 128) (by norm_num) setup.dir input tape c σ hσ
  have setup2 := setupDir74_of_geomKeys setup frame2
  have input2 : InputAt σ2.memory (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  by_cases ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v))
  · rw [(geomDiscFlag74_eq_zero_iff _).mpr ok] at flag2
    obtain ⟨s3, m3, zero3, -⟩ := iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    rcases main74Dict_run point m3 hn setup2 input2 ok (keys2 ok) tape c with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e2 ((zero3 rfl).1 e), ?_⟩
      unfold geomSteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e2 ((zero3 rfl).2 e), M, ?_⟩
      unfold geomSteps74
      omega
  · rw [(geomDiscFlag74_eq_one_iff _).mpr ok] at flag2
    obtain ⟨s3, -, -, nz3⟩ := iteCell_holds (slot := dir74Disc)
      (x := main74Dict) (y := .retInf) tape c
      (by unfold dir74Disc; omega) (by omega) flag2
    have rI : Exec tape Stmt.retInf s3 c 1 (.returned (UDG.Spec.exactDiameter point)) := by
      rw [geomDisc74_exactDiameter hn point ok]
      exact Exec.retInf
    refine Or.inl ⟨Or.inr (Or.inl ok), _, Exec.seqNormal e2 (nz3 one_ne_zero rI), ?_⟩
    unfold geomSteps74
    omega

public theorem main74Prefix_run {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) (tape : BitTape) :
    (Early74 point ∧
      ∃ k, Exec tape main74Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps74 n) ∨
    (¬ Early74 point ∧ ∃ k σ0 L, Exec tape main74Prefix initial.store 0 k (.normal σ0 0) ∧
        Main74At point σ0 L ∧ k ≤ prefixSteps74 n) := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  obtain ⟨k1, σ1, e1, setup1, input1, -, -, -, -, -, -, hk1⟩ :=
    setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init tape 0
      initial.store rfl
  have cell1 : Holds σ1.memory dir74N n := setup1.dir.1
  obtain ⟨s2, m2, zero2, nz2⟩ := iteCell_holds (slot := dir74N) (a := n)
    (x := main74Zero) (y := main74Geom) tape 0
    (by unfold dir74N; omega) (by omega) cell1
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · left
    obtain ⟨s3, e3, r1, -, -⟩ := loadRankArcControl_exec (σ := s2) (slot := dir74N) (tape := tape)
      (cursor := 0) 1 7 (by unfold dir74N; omega) (by rw [m2]; exact cell1)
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
    refine ⟨Or.inl h0, _, Exec.seqNormal e1 ((zero2 h0).1 runZ), ?_⟩
    unfold earlySteps74
    omega
  · rcases main74Geom_run point m2 hn setup1 input1 tape 0 with
      ⟨early, k, e, hk⟩ | ⟨ne, k, σ0, L, e, M, hk⟩
    · refine Or.inl ⟨early, _, Exec.seqNormal e1 (nz2 (by omega) e), ?_⟩
      unfold earlySteps74
      omega
    · refine Or.inr ⟨ne, _, σ0, L, Exec.seqNormal e1 (nz2 (by omega) e), M, ?_⟩
      unfold prefixSteps74
      omega

public theorem main74Prefix_cases {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early74 point ∧ ∀ tape, ∃ k, Exec tape main74Prefix initial.store 0 k
        (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps74 n) ∨
    (¬ Early74 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main74Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main74At point σ0 L ∧ k0 ≤ prefixSteps74 n) := by
  by_cases early : Early74 point
  · refine Or.inl ⟨early, fun tape ↦ ?_⟩
    rcases main74Prefix_run point init tape with ⟨-, h⟩ | ⟨ne, -⟩
    · exact h
    · exact absurd early ne
  · rcases main74Prefix_run point init (fun _ ↦ false) with ⟨e, -⟩ | ⟨-, k0, σ0, L, run, M, hk⟩
    · exact absurd e early
    · exact Or.inr ⟨early, k0, σ0, L,
        fun tape ↦ run.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), M, hk⟩

public theorem main74_early {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    (runs : ∀ tape, ∃ k, Exec tape main74Prefix initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps74 n) :
    (∀ tape steps, observe (main74 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main74 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main74 cont).toProgram 96 point tape) ∧
      expectedSteps (main74 cont).toProgram 96 n point ≤ earlySteps74 n := by
  have full : ∀ tape, ∃ k, Exec tape (main74 cont) initial.store 0 k
      (.returned (UDG.Spec.exactDiameter point)) ∧ k ≤ earlySteps74 n := fun tape ↦ by
    obtain ⟨k, e, hk⟩ := runs tape
    exact ⟨k, Exec.seqReturned e, hk⟩
  obtain ⟨nf, val, ret⟩ := lasVegasInput_of_ae_exec init (UDG.Spec.exactDiameter point)
    (ae_of_all _ fun tape ↦ (full tape).imp fun _ h ↦ h.1)
  refine ⟨nf, val, ret, ?_⟩
  unfold expectedSteps
  calc ∫⁻ tape, machineRuntime (main74 cont).toProgram 96 point tape ∂fairTape
      ≤ ∫⁻ _tape, (earlySteps74 n : ℝ≥0∞) ∂fairTape := lintegral_mono fun tape ↦ by
        obtain ⟨k, e, hk⟩ := full tape
        rw [(returns_of_exec init e).2.2.2]
        exact Nat.mono_cast hk
    _ = earlySteps74 n := by rw [lintegral_const, fairTape_univ, mul_one]

public theorem main74_mainPath {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main74Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main74At point σ0 L)
    (C : (Fin (table74Len (main74Ctx point L)) → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin (table74Len (main74Ctx point L)) → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) →
      StoresTable final (regionBase n .table) t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix cont final 0 steps
            (.returned (UDG.Spec.exactDiameter point))) :
    (∀ tape steps, observe (main74 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main74 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main74 cont).toProgram 96 point tape) ∧
      expectedSteps (main74 cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main74Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main74Ctx point L)) → Bool,
            (∏ j, bernProb n ((main74Ctx point L).Δ ^ 2) (t j)) * C t := by
  obtain ⟨pos, le⟩ := sampler74_mainPath_pos_le (ctx := main74Ctx point L) rfl M.main
  obtain ⟨fits, apart, room, -⟩ := sampler74_params M.static.paper le
  have h := mainPath_of_prefix_bernFamily_tapeFree init σ0 main74Prefix (main74 cont) cont k0 0
    prefixRun pos le fits apart room M.bern (compose_seq_prefix_bernFamily prefixRun)
    (UDG.Spec.exactDiameter point) C free
  simpa only [Nat.cast_zero, add_zero] using h

public theorem main74_cases {n : ℕ} (cont : Stmt) (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    (Early74 point ∧
      (∀ tape steps, observe (main74 cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main74 cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main74 cont).toProgram 96 point tape) ∧
      expectedSteps (main74 cont).toProgram 96 n point ≤ earlySteps74 n) ∨
    (¬ Early74 point ∧ ∃ k0 σ0 L,
      (∀ tape, Exec tape main74Prefix initial.store 0 k0 (.normal σ0 0)) ∧
        Main74At point σ0 L ∧ k0 ≤ prefixSteps74 n) := by
  rcases main74Prefix_cases point init with ⟨early, runs⟩ | h
  · exact Or.inl ⟨early, main74_early cont point init runs⟩
  · exact Or.inr h

#print axioms main74Body_run
#print axioms main74Dict_run
#print axioms main74Geom_run
#print axioms main74Prefix_run
#print axioms main74Prefix_cases
#print axioms main74_early
#print axioms main74_mainPath
#print axioms main74_cases

end BaselineAudit
