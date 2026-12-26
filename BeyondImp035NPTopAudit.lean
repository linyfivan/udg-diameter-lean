module

public import BeyondImp035StageAudit
public import BeyondImp033NPCoverAudit
public import BeyondImp033NPSafeAudit
public import BeyondImp035NPCatalogueAudit
public import BeyondImp035NPSmallSafeAudit

set_option autoImplicit false

namespace BeyondImp035NPTop

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp033Driver
  BeyondImp034Stage BeyondImp035Stage BeyondImp035Partition BeyondImp035Small BeyondImp035NPSmallSafe
open scoped ENNReal

section Glue

variable {w : ℕ}

public theorem SafeAtG.iteHolds {U : Catalogue w} {slot a : ℕ} {x y : Stmt} {m : Mem w}
    (fits : slot < 2 ^ w) (afits : a < 2 ^ w) (cell : Holds m slot a)
    (hx : a = 0 → SafeAtG U x m) (hy : a ≠ 0 → SafeAtG U y m) :
    SafeAtG U (BaselineAudit.iteCell slot x y) m :=
  SafeAtG.iteCell fits cell
    (fun hv ↦ hx (by
      by_contra h
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero h) afits hv))
    (fun hv ↦ hy (by rintro rfl; exact hv (by simp)))

public theorem copyWordCell_realFree (src dst : ℕ) : (copyWordCell src dst).RealFree = true := rfl

public theorem copyWordCell_memSpec {src dst : ℕ} {m : Mem w} {v : BitVec w}
    (sf : src < 2 ^ w) (df : dst < 2 ^ w) (cell : m (BitVec.ofNat w src) = some (.word v)) :
    MemSpec (copyWordCell src dst) m fun k m' ↦ k = 4 ∧ m' = cellUpdate m dst (.word v) := by
  intro tape c σ hm
  subst hm
  obtain ⟨out, run, hout⟩ := copyWordCell_exec (σ := σ) (tape := tape) (cursor := c) sf df cell
  exact ⟨4, out, run, rfl, hout⟩

public theorem SafeAtG.retInf {U : Catalogue w} {m : Mem w} : SafeAtG U .retInf m :=
  SafeAtG.of_realFree_check rfl (by decide)

public theorem sampler74Prologue_realFree : sampler74Prologue.RealFree = true := rfl

public theorem sampler74Prologue_gCheck :
    sampler74Prologue.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by decide

public theorem SafeAtG.sampler74Prologue {U : Catalogue w} {m : Mem w} :
    SafeAtG U sampler74Prologue m :=
  SafeAtG.of_realFree_check sampler74Prologue_realFree sampler74Prologue_gCheck

end Glue

section Helpers

theorem top_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

theorem top_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

theorem top_inputAt_of_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : FrameOn W31Extra m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine top_inputAt_of_same h (su31_same_of_frameOn (lo := regionBase n .input)
    (hi := regionBase n .input + 2 * n + 1) f fun i li _ ↦ ?_) (by omega) le_rfl (by omega)
  unfold W31Extra
  omega

theorem top_setupDir35X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

public theorem SafeAtG.main74Zero {w : ℕ} {U : Catalogue w} {m : Mem w} :
    SafeAtG U main74Zero m :=
  SafeAtG.of_realFree_check rfl (by decide)

end Helpers

section Geom

variable {n : ℕ} {point : Input n}

public theorem body35Tail_safe {m5 : Mem (wordWidth 96 n)} {L : StaticData74 n}
    (static5 : Static74 m5 (main35Ctx point L) L) :
    SafeAtG (BaselineEntry35 point)
      (.seq (copyWordCell dir74E dir74Ans) (.seq small35 sampler74Prologue)) m5 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have cs := copyWordCell_memSpec (src := dir74E) (dst := dir74Ans)
    (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5.dirs.E
  refine SafeAtG.bind cs (SafeAtG.of_realFree_memSpec (copyWordCell_realFree _ _) cs) ?_
  rintro k6 m6 ⟨-, rfl⟩
  have static6 : Static74 (cellUpdate m5 dir74Ans
      (.word (BitVec.ofNat _ (main35Ctx point L).E))) (main35Ctx point L) L :=
    static5.cellUpdate_ans (by omega) _
  have ans6 : Holds (cellUpdate m5 dir74Ans (.word (BitVec.ofNat _ (main35Ctx point L).E)))
      208 (main35Ctx point L).E := cellUpdate_same _ _ _
  obtain ⟨hc, -, -⟩ := static5.small_hyps
  have sfit := segments_fit n
  have hE : (main35Ctx point L).E ≤ n := static5.E_eq ▸ sm_E_le hc
  exact SafeAtG.seq (P := fun _ ↦ True)
    (small35_safe static6 (p35Delta_le_self n) ans6 (by omega))
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.sampler74Prologue

public theorem main35Body_safe {m : Mem (wordWidth 96 n)} (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p35Delta n) = 0) :
    SafeAtG (BaselineEntry35 point) main35Body m := by
  have pE : ProduceEntry35 point m := produceEntry35_of_hyps setup input ready main
  unfold main35Body
  refine SafeAtG.seq (SafeAtG.unit fun σ hσ ↦ .produce (hσ ▸ pE)) (produceEntry35_postOn pE) ?_
  rintro m5 ⟨-, L, static5, -, -, -⟩
  exact body35Tail_safe static5

public theorem pairs35_safe_exact {m : Mem (wordWidth 96 n)} (h : AllPairsEntry35 point m) :
    SafeAtG (BaselineEntry35 point) (allPairs74 bfs74) m ∧
      ∀ (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (k : ℕ)
        (out : Outcome (wordWidth 96 n)), σ.memory = m →
        Exec tape (allPairs74 bfs74) σ c k out → out = .returned (exactDiameter point) := by
  refine ⟨SafeAtG.unit fun σ hσ ↦ .pairs (hσ ▸ h), fun tape c σ k out hm run ↦ ?_⟩
  obtain ⟨k₀, e, -⟩ := allPairsEntry35_returns h tape c σ hm
  exact ((e.deterministic run).2).symm

public theorem main35Dict_safe {m : Mem (wordWidth 96 n)} (kE : KeysEntry35 point m)
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v)) :
    SafeAtG (BaselineEntry35 point) main35Dict m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have hn := kE.pos
  have ds := geomDictProg74_spec (C := 128) hn (by norm_num) kE.setup.dir ok keys
  unfold main35Dict
  refine SafeAtG.bind ds (dict35 kE ok keys) ?_
  rintro k3 m3 ⟨ready3, frame3, -⟩
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir35X m3 n := kE.setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt m3 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top_inputAt_of_same kE.input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p35Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  exact SafeAtG.iteHolds (by unfold dir74Small; omega) (by omega) setup3.small
    (fun main ↦ main35Body_safe setup3 input3 ready3 main) fun early ↦
      (pairs35_safe_exact (allPairsEntry35_of_hyps hn setup3 input3 ready3 early)).1

public theorem main35Geom_safe {m : Mem (wordWidth 96 n)} (hn : 0 < n) (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    SafeAtG (BaselineEntry35 point) main35Geom m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have kE : KeysEntry35 point m := keysEntry35_of_hyps hn setup input
  have ks := keysEntry35_spec kE
  unfold main35Geom
  refine SafeAtG.bind ks (SafeAtG.unit fun σ hσ ↦ .keys (hσ ▸ kE)) ?_
  rintro k2 m2 ⟨flag2, keys2, frame2, -⟩
  have setup2 := top_setupDir35X_of_geomKeys setup frame2
  have input2 : InputAt m2 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  have gf : geomDiscFlag74 (fun v ↦ halfCoordinates (point v)) ≤ 1 := by
    unfold geomDiscFlag74; split_ifs <;> omega
  refine SafeAtG.iteHolds (by unfold dir74Disc; omega) (by omega) flag2 (fun h0 ↦ ?_)
    fun _ ↦ SafeAtG.retInf
  have ok := (geomDiscFlag74_eq_zero_iff _).mp h0
  exact main35Dict_safe (keysEntry35_of_hyps hn setup2 input2) ok (keys2 ok)

end Geom

section Prefix

public theorem main35Prefix_safe {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    SafeAtG (BaselineEntry35 point) main35Prefix initial.store.memory := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s1 := setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init
  unfold main35Prefix
  refine SafeAtG.bind s1
    (SafeAtG.unit fun σ hσ ↦ .setup (by rw [hσ]; exact initialState_inputAt init)) ?_
  rintro k1 m1 ⟨setup1, input1, -⟩
  have sp := pr31Patch_spec (C := 128) (by norm_num) setup1
  refine SafeAtG.bind sp (SafeAtG.of_realFree_memSpec rfl sp) ?_
  rintro kp mp ⟨setupP, frameP, -⟩
  have sx := setup31Extra_stage n mp setupP
  refine SafeAtG.bind sx (SafeAtG.of_realFree_memSpec rfl sx) ?_
  rintro kx mx ⟨extraX, frameX, -⟩
  have setupX : SetupDir31X mx n :=
    ⟨setupP.of_extraFrame frameX (by unfold cstackBase; omega), extraX⟩
  have sq := pr35Patch_spec_X (C := 128) (by norm_num) setupX
  refine SafeAtG.bind sq (SafeAtG.of_realFree_memSpec rfl sq) ?_
  rintro kq mq ⟨setupQ, extraQ, frameQ, -⟩
  have inputQ : InputAt mq (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top_inputAt_of_patch (top_inputAt_of_extra (top_inputAt_of_patch input1 frameP) frameX)
      frameQ
  have cellQ : Holds mq dir74N n := setupQ.dir.1
  refine SafeAtG.iteCell (by unfold dir74N; omega) cellQ (fun _ ↦ SafeAtG.main74Zero)
    fun hv ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hv (by subst h; rfl)
  exact main35Geom_safe hn ⟨setupQ, extraQ⟩ inputQ

end Prefix

section MainBranch

public theorem main35_mainBranch {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main35At point σ0 L) :
    ∀ᵐ tape ∂fairTape, ∃ (k : ℕ) (final : Store (wordWidth 96 n)) (cursor : ℕ)
      (t : Fin (table74Len (main35Ctx point L)) → Bool),
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) ∧
      StoresTable final (regionBase n .table) t ∧
      ∃ k', Exec tape cont35 final cursor k' (.returned (exactDiameter point)) := by
  obtain ⟨C, C1, -, -, h⟩ :=
    BeyondImp035Driver.rounds35_constants 1 one_pos BeyondImp035Piece.round35Piece_constants
  have hspec := (h BeyondImp035Driver.cgDrv35 le_rfl).2
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main35Ctx point L) pos le
  filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room M.bern,
    bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern,
    stg31_ae_allCursors pos hMb (1 * (main35Ctx point L).Δ ^ 2)] with tape hterm hout hall
  obtain ⟨k, final, cursor, run⟩ := hterm
  have table : StoresTable final (regionBase n .table)
      (bernOutcomeVec n ((main35Ctx point L).Δ ^ 2) (table74Len (main35Ctx point L)) tape) :=
    fun j ↦ hout k final cursor run j j.isLt
  obtain ⟨σ1, midRun, ready, free⟩ := mn35_stage hspec (queryConsts74_T _ C C1 1) point M
    ⟨0, pos⟩ _ tape k final cursor run table
  obtain ⟨k', hk'⟩ := stg31_next_returns hbw hMb hq hfit midRun ready
    (stg31_composeNext_seq _ _ _) free (hall cursor)
  exact ⟨k, final, cursor, _, run, table, k', hk'⟩

end MainBranch

section AeExec

public theorem main35Full_ae_exec {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∃ k,
      Exec tape main35Full initial.store 0 k (.returned (exactDiameter point)) := by
  rcases main35Prefix_cases point init with ⟨-, runs⟩ | ⟨-, k0, σ0, L, prefixRun, M, -⟩
  · refine ae_of_all _ fun tape ↦ ?_
    obtain ⟨k, e, -⟩ := runs tape
    exact ⟨k, Exec.seqReturned e⟩
  · filter_upwards [main35_mainBranch M] with tape h
    obtain ⟨k, final, cursor, t, run, -, k', hk'⟩ := h
    exact ⟨_, compose_seq_prefix_bernFamily prefixRun run hk'⟩

end AeExec

section PreDraw

variable {w : ℕ}

public theorem smpPreDraw_realFree (C : ℕ) : (smpPreDrawProgram C).RealFree = true := rfl

public theorem SafeAtG.smpPreDraw {U : Catalogue w} {m : Mem w} {C M b p N : ℕ}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams m C M b)
    (hcount : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p))) :
    SafeAtG U (smpPreDrawProgram C) m :=
  SafeAtG.of_realFree_erased (smpPreDraw_realFree C) fun tape c σ k out hm run ↦ by
    subst hm
    cases hd : driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) with
    | none => exact absurd run (smpPreDraw_none hbw hMb hp hfit params hcount hptr hd k out)
    | some pr =>
      obtain ⟨l, kd⟩ := pr
      obtain ⟨st, out', run', -⟩ := smpPreDraw_exec (σ := Store.erasedRegs σ.memory)
        hbw hMb hp hfit params hcount hptr hd
      exact ⟨_, _, run'⟩

public theorem PostOn.smpPreDraw {m : Mem w} {C M b p N : ℕ}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams m C M b)
    (hcount : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p))) :
    PostOn (smpPreDrawProgram C) m
      (fun m' ↦ ∃ l : List (Fin M), l.length = N ∧ SmpPreInv m' m C p N l) := by
  intro tape c σ k σ' c' hm run
  subst hm
  cases hd : driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) with
  | none => exact absurd run (smpPreDraw_none hbw hMb hp hfit params hcount hptr hd k _)
  | some pr =>
    obtain ⟨l, kd⟩ := pr
    obtain ⟨st, out, run', hlen, -, inv, -⟩ :=
      smpPreDraw_exec (σ := σ) hbw hMb hp hfit params hcount hptr hd
    obtain ⟨-, e⟩ := run'.deterministic run
    obtain ⟨rfl, -⟩ := Outcome.normal.inj e
    exact ⟨l, hlen, inv⟩

end PreDraw

section Cont

@[expose] public def Cont35RestSafe : Prop :=
  ∀ {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
    Main35At point σ0 L →
    ∀ (t : Fin (table74Len (main35Ctx point L)) → Bool) (m1 : Mem (wordWidth 96 n)),
      Base31 (main35Ctx point L) L t
        (max (main35Ctx point L).E
          (smallEccMax35 L (main35Ctx point L).graph (main35Ctx point L).Δ)) m1 →
      ∀ (l : List (Fin n)) (out : Mem (wordWidth 96 n)),
        l.length = 1 * (main35Ctx point L).Δ ^ 2 →
        SmpPreInv out m1 128 (lay31Draws n) (1 * (main35Ctx point L).Δ ^ 2) l →
        SafeAtG (BaselineEntry35 point) cont35Rest out

public theorem cont35_safe (hRest : Cont35RestSafe) {n : ℕ} {point : Input n}
    {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n} (M : Main35At point σ0 L)
    (t : Fin (table74Len (main35Ctx point L)) → Bool) {tape : BitTape} {k cursor : ℕ}
    {final : Store (wordWidth 96 n)}
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    SafeAtG (BaselineEntry35 point) cont35 final.memory := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨st, rd, ans, bits⟩ :=
    sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  have frame := bernFamilyProgram_frame pos le fits apart room M.bern run
  have dirX : Dir31Extra final.memory n :=
    Dir31Extra.of_frameOn M.extra frame (fun i l u h ↦ by
      have tv : regionBase n .table = 2 * seg n := rfl
      have low := low_le_seg n
      have e : low74Sampler = 32 := rfl
      rcases h with h | ⟨h, -⟩ <;> omega) (by omega)
  have base : Base31 (main35Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  have spec := draws34Prologue_spec (K := (main35Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main35Ctx point L) pos le
  unfold cont35
  refine SafeAtG.bind spec (SafeAtG.of_realFree_memSpec rfl spec) ?_
  rintro k1 m1 ⟨-, rfl⟩
  have base1 := mn31_base_frame base
    (draws34Mem_frame ((main35Ctx point L).Δ ^ 2) final.memory) fun a h ↦ h
  have params : SmpParams (draws34Mem ((main35Ctx point L).Δ ^ 2) final.memory) 128 n
      (lay31D n) := by
    refine ⟨?_, ?_⟩
    · unfold draws34Mem
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact cellUpdate_same _ _ _
    · show draws34Mem _ final.memory (BitVec.ofNat _ 129) = _
      unfold draws34Mem
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact cellUpdate_same _ _ _
  have hcount : draws34Mem ((main35Ctx point L).Δ ^ 2) final.memory
      (BitVec.ofNat _ (128 + 3)) =
      some (.word (BitVec.ofNat _ (1 * (main35Ctx point L).Δ ^ 2))) := by
    rw [one_mul]
    show draws34Mem _ final.memory (BitVec.ofNat _ 131) = _
    unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  have hptr : draws34Mem ((main35Ctx point L).Δ ^ 2) final.memory
      (BitVec.ofNat _ (128 + 4)) = some (.word (BitVec.ofNat _ (lay31Draws n))) := by
    show draws34Mem _ final.memory (BitVec.ofNat _ 132) = _
    unfold draws34Mem
    exact cellUpdate_same _ _ _
  refine SafeAtG.seq (SafeAtG.smpPreDraw hbw hMb hq hfit params hcount hptr)
    (PostOn.smpPreDraw hbw hMb hq hfit params hcount hptr) ?_
  rintro out ⟨l, hlen, inv⟩
  exact hRest point σ0 L M t _ base1 l out hlen inv

end Cont

section Assembly

public theorem main35Full_execUG_ae (hRest : Cont35RestSafe) {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∀ (k : ℕ) (out : Outcome (wordWidth 96 n)),
      Exec tape main35Full initial.store 0 k out →
      ExecUG (BaselineEntry35 point) tape main35Full initial.store 0 k out := by
  have pre := main35Prefix_safe point init
  rcases main35Prefix_cases point init with ⟨-, runs⟩ | ⟨-, k0, σ0, L, prefixRun, M, -⟩
  · refine ae_of_all _ fun tape k out run ↦ ?_
    unfold main35Full main35 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨k', e, -⟩ := runs tape
      exact absurd (e.deterministic r1).2 (by simp)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)
  · obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
    filter_upwards [bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern]
      with tape hout
    intro k out run
    unfold main35Full main35 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨-, e⟩ := (prefixRun tape).deterministic r1
      obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
      refine .seqNormal (pre _ _ _ _ _ rfl r1) ?_
      cases r2 with
      | seqNormal r3 r4 =>
        exact .seqNormal (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
          (cont35_safe hRest M _ r3 (fun j ↦ hout _ _ _ r3 j j.isLt) _ _ _ _ _ rfl r4)
      | seqReturned r3 => exact .seqReturned (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)

public theorem npAEReturns_main35Full (hRest : Cont35RestSafe) :
    NPAEReturns 96 (fun _ point ↦ BaselineEntry35 point) main35Full := by
  intro n point initial init
  filter_upwards [main35Full_ae_exec point init, main35Full_execUG_ae hRest point init]
    with tape h hU
  obtain ⟨k, run⟩ := h
  exact ⟨k, _, hU k _ run⟩

public theorem npPrefixCover_main35Full (hRest : Cont35RestSafe) :
    NPPrefixCover 96 (fun _ point ↦ BaselineEntry35 point) main35Full :=
  npPrefixCover_of_aeReturns (npAEReturns_main35Full hRest)

end Assembly

end BeyondImp035NPTop

#print axioms BeyondImp035NPTop.SafeAtG.iteHolds
#print axioms BeyondImp035NPTop.copyWordCell_memSpec
#print axioms BeyondImp035NPTop.SafeAtG.retInf
#print axioms BeyondImp035NPTop.sampler74Prologue_gCheck
#print axioms BeyondImp035NPTop.SafeAtG.sampler74Prologue
#print axioms BeyondImp035NPTop.SafeAtG.main74Zero
#print axioms BeyondImp035NPTop.body35Tail_safe
#print axioms BeyondImp035NPTop.main35Body_safe
#print axioms BeyondImp035NPTop.pairs35_safe_exact
#print axioms BeyondImp035NPTop.main35Dict_safe
#print axioms BeyondImp035NPTop.main35Geom_safe
#print axioms BeyondImp035NPTop.main35Prefix_safe
#print axioms BeyondImp035NPTop.main35_mainBranch
#print axioms BeyondImp035NPTop.main35Full_ae_exec
#print axioms BeyondImp035NPTop.SafeAtG.smpPreDraw
#print axioms BeyondImp035NPTop.PostOn.smpPreDraw
#print axioms BeyondImp035NPTop.cont35_safe
#print axioms BeyondImp035NPTop.main35Full_execUG_ae
#print axioms BeyondImp035NPTop.npAEReturns_main35Full
#print axioms BeyondImp035NPTop.npPrefixCover_main35Full
#print axioms BeyondImp035NPTop.copyWordCell_realFree
#print axioms BeyondImp035NPTop.sampler74Prologue_realFree
#print axioms BeyondImp035NPTop.smpPreDraw_realFree
