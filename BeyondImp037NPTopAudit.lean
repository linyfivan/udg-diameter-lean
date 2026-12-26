module

public import BeyondImp037StageAudit
public import BeyondImp033NPCoverAudit
public import BeyondImp033NPSafeAudit
public import BeyondImp037NPCatalogueAudit
public import BeyondImp037NPRestIfaceAudit
public import BeyondImp035NPTopAudit

set_option autoImplicit false

namespace BeyondImp037NPTop

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp033Driver
  BeyondImp034Stage BeyondImp035Partition BeyondImp035Small BeyondImp036Param
  BeyondImp037Param BeyondImp037Prefix BeyondImp037Stage BeyondImp037Driver BeyondImp037Wrap
  BeyondImp035NPTop BeyondImp037NPRest
open scoped ENNReal

section Helpers

theorem top37_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

theorem top37_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

theorem top37_inputAt_of_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : FrameOn W31Extra m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine top37_inputAt_of_same h (su31_same_of_frameOn (lo := regionBase n .input)
    (hi := regionBase n .input + 2 * n + 1) f fun i li _ ↦ ?_) (by omega) le_rfl (by omega)
  unfold W31Extra
  omega

theorem top37_setupDir37X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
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

public theorem pr37Patch_realFree : (pr37Patch 128).RealFree = true := rfl

end Helpers

section Geom

variable {n : ℕ} {point : Input n}

public theorem main37Body_safe {m : Mem (wordWidth 96 n)} (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p37Delta n) = 0) :
    SafeAtG (BaselineEntry37 point) main37Body m := by
  have pE : ProduceEntry37 point m := produceEntry37_of_hyps setup input ready main
  unfold main37Body
  refine SafeAtG.seq (SafeAtG.unit fun σ hσ ↦ .produce (hσ ▸ pE)) (produceEntry37_postOn pE) ?_
  rintro m5 ⟨-, L, static5, -, -, -⟩
  exact body37Tail_safe37 static5 main

public theorem pairs37_safe_exact {m : Mem (wordWidth 96 n)} (h : AllPairsEntry37 point m) :
    SafeAtG (BaselineEntry37 point) (allPairs74 bfs74) m ∧
      ∀ (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (k : ℕ)
        (out : Outcome (wordWidth 96 n)), σ.memory = m →
        Exec tape (allPairs74 bfs74) σ c k out → out = .returned (exactDiameter point) := by
  refine ⟨SafeAtG.unit fun σ hσ ↦ .pairs (hσ ▸ h), fun tape c σ k out hm run ↦ ?_⟩
  obtain ⟨k₀, e, -⟩ := allPairsEntry37_returns h tape c σ hm
  exact ((e.deterministic run).2).symm

public theorem main37Dict_safe {m : Mem (wordWidth 96 n)} (kE : KeysEntry37 point m)
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v)) :
    SafeAtG (BaselineEntry37 point) main37Dict m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have hn := kE.pos
  have ds := geomDictProg74_spec (C := 128) hn (by norm_num) kE.setup.dir ok keys
  unfold main37Dict
  refine SafeAtG.bind ds (dict37 kE ok keys) ?_
  rintro k3 m3 ⟨ready3, frame3, -⟩
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir37X m3 n := kE.setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt m3 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top37_inputAt_of_same kE.input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p37Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  exact SafeAtG.iteHolds (by unfold dir74Small; omega) (by omega) setup3.small
    (fun main ↦ main37Body_safe setup3 input3 ready3 main) fun early ↦
      (pairs37_safe_exact (allPairsEntry37_of_hyps hn setup3 input3 ready3 early)).1

public theorem main37Geom_safe {m : Mem (wordWidth 96 n)} (hn : 0 < n) (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    SafeAtG (BaselineEntry37 point) main37Geom m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have kE : KeysEntry37 point m := keysEntry37_of_hyps hn setup input
  have ks := keysEntry37_spec kE
  unfold main37Geom
  refine SafeAtG.bind ks (SafeAtG.unit fun σ hσ ↦ .keys (hσ ▸ kE)) ?_
  rintro k2 m2 ⟨flag2, keys2, frame2, -⟩
  have setup2 := top37_setupDir37X_of_geomKeys setup frame2
  have input2 : InputAt m2 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top37_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  have gf : geomDiscFlag74 (fun v ↦ halfCoordinates (point v)) ≤ 1 := by
    unfold geomDiscFlag74; split_ifs <;> omega
  refine SafeAtG.iteHolds (by unfold dir74Disc; omega) (by omega) flag2 (fun h0 ↦ ?_)
    fun _ ↦ SafeAtG.retInf
  have ok := (geomDiscFlag74_eq_zero_iff _).mp h0
  exact main37Dict_safe (keysEntry37_of_hyps hn setup2 input2) ok (keys2 ok)

end Geom

section Prefix

public theorem main37Prefix_safe {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    SafeAtG (BaselineEntry37 point) main37Prefix initial.store.memory := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s1 := setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init
  unfold main37Prefix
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
  have sq := pr37Patch_spec_X (C := 128) (by norm_num) setupX
  refine SafeAtG.bind sq (SafeAtG.of_realFree_memSpec pr37Patch_realFree sq) ?_
  rintro kq mq ⟨setupQ, extraQ, frameQ, -⟩
  have inputQ : InputAt mq (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top37_inputAt_of_patch (top37_inputAt_of_extra (top37_inputAt_of_patch input1 frameP) frameX)
      frameQ
  have cellQ : Holds mq dir74N n := setupQ.dir.1
  refine SafeAtG.iteCell (by unfold dir74N; omega) cellQ (fun _ ↦ SafeAtG.main74Zero)
    fun hv ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hv (by subst h; rfl)
  exact main37Geom_safe hn ⟨setupQ, extraQ⟩ inputQ

end Prefix

section MainBranch

public theorem main37_mainBranch {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main37At point σ0 L) :
    ∀ᵐ tape ∂fairTape, ∃ (k : ℕ) (final : Store (wordWidth 96 n)) (cursor : ℕ)
      (t : Fin (table74Len (main37Ctx point L)) → Bool),
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) ∧
      StoresTable final (regionBase n .table) t ∧
      ∃ k', Exec tape cont37 final cursor k' (.returned (exactDiameter point)) := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  have hspec : Rounds37ChargedAt (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 1 n 1000)
      (BeyondImp036Wrap.cgStar36 cgP37) 16 :=
    rounds37_chargedAt cgS37_facts.2.1 le_rfl rep Cpos.le C1pos lin
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main37Ctx point L) pos le
  filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room M.bern,
    bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern,
    stg31_ae_allCursors pos hMb (1 * (main37Ctx point L).Δ ^ 2)] with tape hterm hout hall
  obtain ⟨k, final, cursor, run⟩ := hterm
  have table : StoresTable final (regionBase n .table)
      (bernOutcomeVec n ((main37Ctx point L).Δ ^ 2) (table74Len (main37Ctx point L)) tape) :=
    fun j ↦ hout k final cursor run j j.isLt
  obtain ⟨σ1, midRun, ready, free⟩ := mn37_stage hspec point M ⟨0, pos⟩ _ tape k final cursor
    run table
  obtain ⟨k', hk'⟩ := stg31_next_returns hbw hMb hq hfit midRun ready
    (stg31_composeNext_seq _ _ _) free (hall cursor)
  exact ⟨k, final, cursor, _, run, table, k', hk'⟩

end MainBranch

section AeExec

public theorem main37Full_ae_exec {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∃ k,
      Exec tape main37Full initial.store 0 k (.returned (exactDiameter point)) := by
  rcases main37Prefix_cases point init with ⟨-, runs⟩ | ⟨-, k0, σ0, L, prefixRun, M, -⟩
  · refine ae_of_all _ fun tape ↦ ?_
    obtain ⟨k, e, -⟩ := runs tape
    exact ⟨k, Exec.seqReturned e⟩
  · filter_upwards [main37_mainBranch M] with tape h
    obtain ⟨k, final, cursor, t, run, -, k', hk'⟩ := h
    exact ⟨_, compose_seq_prefix_bernFamily prefixRun run hk'⟩

end AeExec

section Cont

public theorem cont37_safe (hRest : Cont37RestSafe) {n : ℕ} {point : Input n}
    {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n} (M : Main37At point σ0 L)
    (t : Fin (table74Len (main37Ctx point L)) → Bool) {tape : BitTape} {k cursor : ℕ}
    {final : Store (wordWidth 96 n)}
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    SafeAtG (BaselineEntry37 point) cont37 final.memory := by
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
  have base : Base31 (main37Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  have spec := draws34Prologue_spec (K := (main37Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main37Ctx point L) pos le
  unfold cont37
  refine SafeAtG.bind spec (SafeAtG.of_realFree_memSpec rfl spec) ?_
  rintro k1 m1 ⟨-, rfl⟩
  have base1 := mn31_base_frame base
    (draws34Mem_frame ((main37Ctx point L).Δ ^ 2) final.memory) fun a h ↦ h
  have params : SmpParams (draws34Mem ((main37Ctx point L).Δ ^ 2) final.memory) 128 n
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
  have hcount : draws34Mem ((main37Ctx point L).Δ ^ 2) final.memory
      (BitVec.ofNat _ (128 + 3)) =
      some (.word (BitVec.ofNat _ (1 * (main37Ctx point L).Δ ^ 2))) := by
    rw [one_mul]
    show draws34Mem _ final.memory (BitVec.ofNat _ 131) = _
    unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  have hptr : draws34Mem ((main37Ctx point L).Δ ^ 2) final.memory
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

public theorem main37Full_execUG_ae (hRest : Cont37RestSafe) {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∀ (k : ℕ) (out : Outcome (wordWidth 96 n)),
      Exec tape main37Full initial.store 0 k out →
      ExecUG (BaselineEntry37 point) tape main37Full initial.store 0 k out := by
  have pre := main37Prefix_safe point init
  rcases main37Prefix_cases point init with ⟨-, runs⟩ | ⟨-, k0, σ0, L, prefixRun, M, -⟩
  · refine ae_of_all _ fun tape k out run ↦ ?_
    unfold main37Full main37 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨k', e, -⟩ := runs tape
      exact absurd (e.deterministic r1).2 (by simp)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)
  · obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
    filter_upwards [bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern]
      with tape hout
    intro k out run
    unfold main37Full main37 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨-, e⟩ := (prefixRun tape).deterministic r1
      obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
      refine .seqNormal (pre _ _ _ _ _ rfl r1) ?_
      cases r2 with
      | seqNormal r3 r4 =>
        exact .seqNormal (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
          (cont37_safe hRest M _ r3 (fun j ↦ hout _ _ _ r3 j j.isLt) _ _ _ _ _ rfl r4)
      | seqReturned r3 => exact .seqReturned (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)

public theorem npAEReturns_main37Full (hRest : Cont37RestSafe) :
    NPAEReturns 96 (fun _ point ↦ BaselineEntry37 point) main37Full := by
  intro n point initial init
  filter_upwards [main37Full_ae_exec point init, main37Full_execUG_ae hRest point init]
    with tape h hU
  obtain ⟨k, run⟩ := h
  exact ⟨k, _, hU k _ run⟩

public theorem npPrefixCover_main37Full (hRest : Cont37RestSafe) :
    NPPrefixCover 96 (fun _ point ↦ BaselineEntry37 point) main37Full :=
  npPrefixCover_of_aeReturns (npAEReturns_main37Full hRest)

public theorem baselineRelativeNP_main37Full_of (hRest : Cont37RestSafe)
    (wf : main37Full.wellFormedB = true) (overU : Stmt.Over (· ∈ baseUnits37) main37Full) :
    BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry37 point) main37Full :=
  BaselineRelativeNP.of_aeReturns wf overU (fun _ point ↦ baselineEntry37_closed point)
    (npAEReturns_main37Full hRest)

end Assembly

end BeyondImp037NPTop

#print axioms BeyondImp037NPTop.pr37Patch_realFree
#print axioms BeyondImp037NPTop.main37Body_safe
#print axioms BeyondImp037NPTop.pairs37_safe_exact
#print axioms BeyondImp037NPTop.main37Dict_safe
#print axioms BeyondImp037NPTop.main37Geom_safe
#print axioms BeyondImp037NPTop.main37Prefix_safe
#print axioms BeyondImp037NPTop.main37_mainBranch
#print axioms BeyondImp037NPTop.main37Full_ae_exec
#print axioms BeyondImp037NPTop.cont37_safe
#print axioms BeyondImp037NPTop.main37Full_execUG_ae
#print axioms BeyondImp037NPTop.npAEReturns_main37Full
#print axioms BeyondImp037NPTop.npPrefixCover_main37Full
#print axioms BeyondImp037NPTop.baselineRelativeNP_main37Full_of
