module

public import BeyondImp034NPCatalogueAudit
public import BeyondImp033NPSafeAudit
public import BeyondImp035SmallAudit
public import BeyondImp035Step5Audit
public import BeyondImp035ParamAudit

set_option autoImplicit false

namespace UDG.Ram

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags UDG.Spec

@[expose] public def baseUnits35 : List Stmt :=
  [setup74Program 128 128,
   geomKeys74 128,
   produce74,
   smPiece,
   allPairs74 bfs74,
   bfs74,
   rowReport bfs74 128,
   q5TypedPiece74]

public structure KeysEntry35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir35X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))

public structure ProduceEntry35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  setup : SetupDir35X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  main : smallFlag74 n (p35Delta n) = 0

public structure SmEntryAt35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n)
    (p : Fin L.count) (a : ℕ) : Prop where
  st : Static74 m (main35Ctx point L) L
  small : Small35 L (p35Delta n) p
  c180 : Holds m 180 p
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c208 : Holds m 208 a
  fits : a < 2 ^ wordWidth 96 n

@[expose] public def SmEntry35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (p : Fin L.count) (a : ℕ),
    SmEntryAt35 point m L p a

public structure AllPairsEntry35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir35X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  early : smallFlag74 n (p35Delta n) ≠ 0

public structure BfsEntryAt35 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n (p35Delta n)
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74
    (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n,
    Holds m (bfsSeed74 n + u) (mask u)

@[expose] public def BfsEntry35 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ),
    BfsEntryAt35 point m mask k

public structure RowEntryAt35 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool) : Prop where
  st : Static74 m (main35Ctx point L) L
  ready : BfsReady74 (main35Ctx point L).point m
  rowsLo : regionBase n .bfsWork + seg n ≤ P
  rowsFit : P + n < 2 ^ wordWidth 96 n
  hk : k < 2 ^ wordWidth 96 n
  loFit : lo < 2 ^ wordWidth 96 n
  hiFit : hi < 2 ^ wordWidth 96 n
  wpCell : Holds m (128 + 1) P
  kCell : Holds m (128 + 2) k
  nbrCell : m (BitVec.ofNat _ (128 + 3)) =
    some (.word (bitWord _ nbr))
  loCell : Holds m (128 + 4) lo
  hiCell : Holds m (128 + 5) hi
  cxCell : Holds m (128 + 8)
    (regionBase n .input + 1 + 2 * c)
  rcCell : Holds m (128 + 9) r

@[expose] public def RowEntry35 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAt35 point m L c P r k lo hi nbr

public structure Q5EntryAt35 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count)
    (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < (main35Ctx point L).σ
  hp : p ∈ BeyondImp035Partition.selected35 (main35Ctx point L) L
  st : Static74 m (main35Ctx point L) L
  src : RowList74 m (slotBase74 n 1)
    (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p,
    CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u,
      x.2 ≤ (pieceGround74 (main35Ctx point L) L p).card
  stored : ∀ u ∈ L.piece p,
    LocalRuns ord (pieceGround74 (main35Ctx point L) L p)
      (prev p u) (rowS u)
  scratch : PieceScratch74 (main35Ctx point L) L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74
    (pieceGround74 (main35Ctx point L) L p).card

@[expose] public def Q5Entry35 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAt35 point m L i p ord prev rowS

public inductive BaselineEntry35 {n : ℕ} (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory →
      BaselineEntry35 point (setup74Program 128 128) σ
  | keys {σ : Store (wordWidth 96 n)} :
      KeysEntry35 point σ.memory →
      BaselineEntry35 point (geomKeys74 128) σ
  | produce {σ : Store (wordWidth 96 n)} :
      ProduceEntry35 point σ.memory →
      BaselineEntry35 point produce74 σ
  | sm {σ : Store (wordWidth 96 n)} :
      SmEntry35 point σ.memory →
      BaselineEntry35 point smPiece σ
  | pairs {σ : Store (wordWidth 96 n)} :
      AllPairsEntry35 point σ.memory →
      BaselineEntry35 point (allPairs74 bfs74) σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry35 point σ.memory →
      BaselineEntry35 point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry35 point σ.memory →
      BaselineEntry35 point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry35 point σ.memory →
      BaselineEntry35 point q5TypedPiece74 σ

public theorem baselineEntry35_mem {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry35 point st σ) : st ∈ baseUnits35 := by
  cases h <;> simp [baseUnits35]

public theorem baselineEntry35_closed {n : ℕ}
    (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits35 (BaselineEntry35 point) := by
  intro st σ h
  cases h <;> simp [baseUnits35]

public theorem main35Ctx_policy_check {n : ℕ}
    (point : Spec.Input n) (L : StaticData74 n) :
    (main35Ctx point L).Δ = p35Delta n ∧
    (main35Ctx point L).point =
      (fun i ↦ halfCoordinates (point i)) :=
  ⟨rfl, rfl⟩

public theorem distinct35 :
    (baseUnits35.map Stmt.fingerprint).Nodup := by
  decide +kernel

public theorem baseUnits35_length : baseUnits35.length = 8 := rfl

private theorem ne_of_fp35 {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp35_setup :
    (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp35_keys :
    (geomKeys74 128).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp35_produce : produce74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 193)] := by
  decide +kernel
private theorem fp35_sm : smPiece.fingerprint = [(1, 7, 180), (2, 0, 7), (1, 7, 160)] := by
  decide +kernel
private theorem fp35_pairs :
    (allPairs74 bfs74).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 176)] := by
  decide +kernel
private theorem fp35_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp35_row :
    (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp35_q5 : q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel
private theorem fp35_geom : main74Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp35_geom35 :
    main35Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp35_dict :
    (geomDictProg74 128).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 142)] := by
  decide +kernel

local macro "np35_fp_absurd" : tactic => `(tactic|
  exact absurd ‹_ = _› (ne_of_fp35 (by
    simp only [fp35_setup, fp35_keys, fp35_produce, fp35_sm, fp35_pairs, fp35_bfs, fp35_row,
      fp35_q5, fp35_geom, fp35_geom35, fp35_dict]
    decide)))

local macro "np35_inv" : tactic => `(tactic| (cases ‹BaselineEntry35 _ _ _› <;>
  first | assumption | np35_fp_absurd))

section inversion

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry35.setup_inv (h : BaselineEntry35 point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  np35_inv

public theorem BaselineEntry35.keys_inv (h : BaselineEntry35 point (geomKeys74 128) σ) :
    KeysEntry35 point σ.memory := by
  generalize hu : geomKeys74 128 = u at h
  np35_inv

public theorem BaselineEntry35.produce_inv (h : BaselineEntry35 point produce74 σ) :
    ProduceEntry35 point σ.memory := by
  generalize hu : produce74 = u at h
  np35_inv

public theorem BaselineEntry35.sm_inv (h : BaselineEntry35 point smPiece σ) :
    SmEntry35 point σ.memory := by
  generalize hu : smPiece = u at h
  np35_inv

public theorem BaselineEntry35.pairs_inv (h : BaselineEntry35 point (allPairs74 bfs74) σ) :
    AllPairsEntry35 point σ.memory := by
  generalize hu : allPairs74 bfs74 = u at h
  np35_inv

public theorem BaselineEntry35.bfs_inv (h : BaselineEntry35 point bfs74 σ) :
    BfsEntry35 point σ.memory := by
  generalize hu : bfs74 = u at h
  np35_inv

public theorem BaselineEntry35.row_inv (h : BaselineEntry35 point (rowReport bfs74 128) σ) :
    RowEntry35 point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  np35_inv

public theorem BaselineEntry35.q5_inv (h : BaselineEntry35 point q5TypedPiece74 σ) :
    Q5Entry35 point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  np35_inv

end inversion

section Produce

public theorem setupDir35_of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir35 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir35 m' n := by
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

public theorem produce74_spec35 {n : ℕ} (point : Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir35 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p35Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main35Ctx point L) L ∧
      BfsReady74 (main35Ctx point L).point m' ∧
      L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n) := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := p35t_main_pos main
  have hΔ := p35t_main_clog_le main
  have hΔn := p35Delta_le_self n
  have hΔpos : 0 < p35Delta n := by have := p35t_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p35Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setupDir35_of_produceFrame setup f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p35Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setupDir35_of_produceFrame setup₁ f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p35Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p35Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p35Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p35Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceBound74 at mono ⊢
  omega

variable {n : ℕ} {point : Spec.Input n}

public theorem produceEntry35_connected_spec {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry35 point m) (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main35Ctx point L) L ∧
      BfsReady74 (main35Ctx point L).point m' ∧
      L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n) :=
  produce74_spec35 point h.setup.toSetupDir35 h.input h.ready h.main conn

public theorem produceEntry35_disconnected_returns {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry35 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds (p35t_main_pos h.main) point 0
    (p35Delta n) h.setup.dir h.input h.ready disc tape c σ hσ
  refine ⟨k, ?_, hk⟩
  unfold produce74 produce74Front
  exact Exec.seqReturned (Exec.seqReturned e)

public theorem produceEntry35_disconnected_unique {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry35 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    {tape : BitTape} {c k : ℕ} {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m)
    {out : Outcome (wordWidth 96 n)} (run : Exec tape produce74 σ c k out) :
    out = .returned (UDG.Spec.exactDiameter point) ∧ k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k₀, e, hk⟩ := produceEntry35_disconnected_returns h disc tape c σ hσ
  obtain ⟨rfl, rfl⟩ := e.deterministic run
  exact ⟨rfl, hk⟩

public theorem produceEntry35_run {σ : Store (wordWidth 96 n)}
    (h : ProduceEntry35 point σ.memory) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main35Ctx point L) L ∧
        BfsReady74 (main35Ctx point L).point σ'.memory ∧
        L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n)) := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · obtain ⟨k, σ', run, L, st, rd, hB, fr, hk⟩ :=
      produceEntry35_connected_spec h conn tape c σ rfl
    exact .inr ⟨conn, k, σ', L, run, st, rd, hB, fr, hk⟩
  · exact .inl ⟨conn, produceEntry35_disconnected_returns h conn tape c σ rfl⟩

public theorem produceEntry35_postOn {m : Mem (wordWidth 96 n)} (h : ProduceEntry35 point m) :
    PostOn produce74 m fun m' ↦ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ L : StaticData74 n, Static74 m' (main35Ctx point L) L ∧
        BfsReady74 (main35Ctx point L).point m' ∧
        L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) m m' := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · exact (PostOn.of_memSpec (produceEntry35_connected_spec h conn)).mono
      fun m' ⟨_, L, st, rd, hB, fr, _⟩ ↦ ⟨conn, L, st, rd, hB, fr⟩
  · intro tape c σ k σ' c' hm run
    obtain ⟨e, -⟩ := produceEntry35_disconnected_unique h conn hm run
    cases e

public theorem produceEntry35_of_hyps {m : Mem (wordWidth 96 n)} (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p35Delta n) = 0) : ProduceEntry35 point m :=
  ⟨setup, input, ready, main⟩

end Produce

section adequacy

variable {n : ℕ} {point : Spec.Input n}

public theorem keysEntry35_spec {m : Mem (wordWidth 96 n)} (h : KeysEntry35 point m) :
    MemSpec (geomKeys74 128) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m' ∧ k ≤ 145 * (n + 1) :=
  geomKeys74_spec_word (C := 128) (by norm_num) h.setup.dir h.input

public theorem keysEntry35_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    KeysEntry35 point m :=
  ⟨hn, setup, input⟩

public theorem smEntryAt35_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} {a : ℕ} (h : SmEntryAt35 point m L p a) :
    MemSpec smPiece m fun c m' ↦
      Holds m' 208 (max a (L.pieceEccMax (main35Ctx point L).graph p)) ∧
      FrameOn (fun x ↦ smWp n x ∨ x = 208) m m' ∧ c ≤ smPieceCost (main35Ctx point L) L p :=
  smPiece_spec h.st p h.c180 h.c177 h.c178 h.c179 h.c208 h.fits

public theorem smEntryAt35_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    (p : Fin L.count) {a : ℕ} (st : Static74 m (main35Ctx point L) L)
    (small : Small35 L (p35Delta n) p) (c180 : Holds m 180 p)
    (c177 : Holds m 177 (segBase n 27)) (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) (c208 : Holds m 208 a)
    (fits : a < 2 ^ wordWidth 96 n) : SmEntryAt35 point m L p a :=
  ⟨st, small, c180, c177, c178, c179, c208, fits⟩

public theorem allPairsEntry35_returns {m : Mem (wordWidth 96 n)} (h : AllPairsEntry35 point m)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairs74_exactDiameter bfs74_seeds point 0 (p35Delta n) h.setup.dir h.input h.ready tape c σ hσ

public theorem allPairsEntry35_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir35X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (early : smallFlag74 n (p35Delta n) ≠ 0) : AllPairsEntry35 point m :=
  ⟨hn, setup, input, ready, early⟩

public theorem bfsEntryAt35_spec {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAt35 point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p35Delta n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph ctx.graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  refine bfs74_core.spec ctx m mask k h.depthFits h.maskLe ?_ ?_ ?_ h.depth h.marks
  · rw [hΔ]; exact h.dir
  · rw [hpt]; exact h.input
  · rw [hpt]; exact h.ready

public theorem bfsEntryAt35_spec_main35Ctx {m : Mem (wordWidth 96 n)}
    {mask : Fin n → ℕ} {k : ℕ} (h : BfsEntryAt35 point m mask k) (L : StaticData74 n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main35Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n :=
  bfsEntryAt35_spec h (main35Ctx point L) (main35Ctx_policy_check point L).2
    (main35Ctx_policy_check point L).1

public theorem bfsEntryAt35_of_hyps (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p35Delta n)
    {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ} {k : ℕ}
    (hk : k < 2 ^ wordWidth 96 n) (markLe : ∀ u, mask u ≤ 2) (dir : Dir74 m n ctx.Δ)
    (inp : InputAt m (regionBase n .input) ctx.point) (ready : BfsReady74 ctx.point m)
    (depth : Holds m (bfsDepth74 n) k) (marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)) :
    BfsEntryAt35 point m mask k := by
  rw [hpt] at inp ready
  rw [hΔ] at dir
  exact ⟨hk, markLe, dir, inp, ready, depth, marks⟩

public theorem rowEntryAt35_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} (h : RowEntryAt35 point m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow (main35Ctx point L) nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 (main35Ctx point L).point m' ∧ Static74 m' (main35Ctx point L) L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAt35_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m (main35Ctx point L) L) (ready : BfsReady74 (main35Ctx point L).point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAt35 point m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

public theorem q5EntryAt35_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAt35 point m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) (main35Ctx point L) L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' (main35Ctx point L) L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  BeyondImp035Step5.grow74Step5TypedAny_spec rep Cpos C1pos lin T cU (main35Ctx point L) L i p
    ord prev rowS m h.npos h.hi h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

public theorem q5EntryAt35_of_hyps {L : StaticData74 n} (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hi : i < (main35Ctx point L).σ)
    (hp : p ∈ BeyondImp035Partition.selected35 (main35Ctx point L) L)
    (st : Static74 m (main35Ctx point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
      ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (main35Ctx point L) L p).card)
    (stored : ∀ u ∈ L.piece p,
      LocalRuns ord (pieceGround74 (main35Ctx point L) L p) (prev p u) (rowS u))
    (scratch : PieceScratch74 (main35Ctx point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (main35Ctx point L) L p).card) :
    Q5EntryAt35 point m L i p ord prev rowS :=
  ⟨npos, hi, hp, st, src, canon, stored, scratch, c178, c182, c175⟩

end adequacy

section catalogue

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry35.setup_spec
    (h : BaselineEntry35 point (setup74Program 128 128) σ) :
    MemSpec (setup74Program 128 128) σ.memory fun k m' ↦
      SetupDir74 m' n ∧
      InputAt m' (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧
      Same dir74E dir74Small σ.memory m' ∧ Same (dir74Small + 1) 224 σ.memory m' ∧
      Same 250 cstackBase σ.memory m' ∧
      Same (regionBase n .input + 2 * n + 1) (2 ^ wordWidth 96 n) σ.memory m' ∧
      k ≤ setup74Steps n :=
  setupEntry_spec h.setup_inv

public theorem BaselineEntry35.keys_spec (h : BaselineEntry35 point (geomKeys74 128) σ) :
    MemSpec (geomKeys74 128) σ.memory fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n σ.memory m' ∧ k ≤ 145 * (n + 1) :=
  keysEntry35_spec h.keys_inv

public theorem BaselineEntry35.produce_run (h : BaselineEntry35 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main35Ctx point L) L ∧
        BfsReady74 (main35Ctx point L).point σ'.memory ∧
        L.B * p35Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p35Delta n)) :=
  produceEntry35_run h.produce_inv tape c

public theorem BaselineEntry35.sm_spec (h : BaselineEntry35 point smPiece σ) :
    ∃ (L : StaticData74 n) (p : Fin L.count) (a : ℕ),
      MemSpec smPiece σ.memory fun c m' ↦
        Holds m' 208 (max a (L.pieceEccMax (main35Ctx point L).graph p)) ∧
        FrameOn (fun x ↦ smWp n x ∨ x = 208) σ.memory m' ∧
        c ≤ smPieceCost (main35Ctx point L) L p := by
  obtain ⟨L, p, a, e⟩ := h.sm_inv
  exact ⟨L, p, a, smEntryAt35_spec e⟩

public theorem BaselineEntry35.pairs_returns (h : BaselineEntry35 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairsEntry35_returns h.pairs_inv tape c σ rfl

public theorem BaselineEntry35.bfs_spec (h : BaselineEntry35 point bfs74 σ) (L : StaticData74 n) :
    ∃ (mask : Fin n → ℕ) (k : ℕ), MemSpec bfs74 σ.memory fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main35Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) σ.memory m' ∧
      Same low74Query cstackBase σ.memory m' ∧
      Same (seg n) (bfsDist74 n) σ.memory m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) σ.memory m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact ⟨mask, k, bfsEntryAt35_spec_main35Ctx e L⟩

public theorem BaselineEntry35.row_spec (h : BaselineEntry35 point (rowReport bfs74 128) σ) :
    ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
      MemSpec (rowReport bfs74 128) σ.memory fun k' m' ↦
        PositionWords P ((List.finRange n).map fun u ↦
          (reportedRow (main35Ctx point L) nbr lo hi k c u).toNat) m' ∧
        Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
        BfsReady74 (main35Ctx point L).point m' ∧ Static74 m' (main35Ctx point L) L ∧
        FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
          (256 ≤ i ∧ i < seg n) ∨
          (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
          σ.memory m' ∧
        k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  exact ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt35_spec e⟩

public theorem BaselineEntry35.q5_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    (h : BaselineEntry35 point q5TypedPiece74 σ) :
    ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
      (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
      MemSpec q5TypedPiece74 σ.memory fun k m' ↦ ∃ q : Q5Run74 n,
        q.Ok (queryConsts74 T C C1 ε n cU) (main35Ctx point L) L prev ord (i + 1) p
          (∑ u ∈ L.piece p, (rowS u).length) ∧
        RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
        Static74 m' (main35Ctx point L) L ∧
        FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
          (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
          (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
          (regionBase n .query ≤ a ∧ a < segBase n 27)) σ.memory m' ∧
        k ≤ q.cost + q5TypedGlue74 := by
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact ⟨L, i, p, ord, prev, rowS, q5EntryAt35_spec rep Cpos C1pos lin T cU e⟩

end catalogue

public theorem dict35 {n : ℕ} {point : Spec.Input n}
    {m : Mem (wordWidth 96 n)}
    (h : KeysEntry35 point m)
    (ok : geomSpanOk74 (fun i ↦ halfCoordinates (point i)))
    (keys : ∀ v : Fin n,
      Holds m (bfsPrivate74 n + bp74Spare n + v)
        (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) :
    SafeAtG (BaselineEntry35 point) (geomDictProg74 128) m :=
  SafeAtG.of_realFree_memSpec (by decide +kernel)
    (geomDictProg74_spec (C := 128) h.pos (by norm_num)
      h.setup.dir ok keys)

public theorem main35Geom_units :
    main35Geom = .seq (geomKeys74 128) (iteCell dir74Disc
      (.seq (geomDictProg74 128) (iteCell dir74Small
        (.seq produce74 (.seq (copyWordCell dir74E dir74Ans)
          (.seq (.seq small74Setup (whileCell 176
            (.seq smTest35 (.seq (iteCell 187 skipStmt smPiece)
              (.seq (addConstCell 180 180 1) (subConstCell 176 176 1))))))
            sampler74Prologue)))
        (allPairs74 bfs74)))
      .retInf) := rfl

public theorem smBody35_unit :
    smBody35 = .seq smTest35 (.seq (iteCell 187 skipStmt smPiece)
      (.seq (addConstCell 180 180 1) (subConstCell 176 176 1))) := rfl

public theorem main35Geom_vs_main74Geom :
    main35Geom = .seq (geomKeys74 128) (iteCell dir74Disc
      (.seq (geomDictProg74 128) (iteCell dir74Small
        (.seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small35 sampler74Prologue)))
        (allPairs74 bfs74))) .retInf) ∧
    main74Geom = .seq (geomKeys74 128) (iteCell dir74Disc
      (.seq (geomDictProg74 128) (iteCell dir74Small
        (.seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small74 sampler74Prologue)))
        (allPairs74 bfs74))) .retInf) :=
  ⟨rfl, rfl⟩

private theorem main74Geom_ne_keys : main74Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main74Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main35Geom_ne_keys : main35Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main35Geom, Stmt.seq.sizeOf_spec] at this
  omega

public theorem baselineEntry35_not_main74Geom {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} : ¬ BaselineEntry35 point main74Geom σ := by
  intro h
  generalize hu : main74Geom = u at h
  cases h
  case keys => exact main74Geom_ne_keys hu
  all_goals np35_fp_absurd

public theorem baselineEntry35_not_main35Geom {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} : ¬ BaselineEntry35 point main35Geom σ := by
  intro h
  generalize hu : main35Geom = u at h
  cases h
  case keys => exact main35Geom_ne_keys hu
  all_goals np35_fp_absurd

public theorem main74Geom_not_mem : main74Geom ∉ baseUnits35 := by
  intro h
  simp only [baseUnits35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals first | exact main74Geom_ne_keys h | np35_fp_absurd

public theorem main35Geom_not_mem : main35Geom ∉ baseUnits35 := by
  intro h
  simp only [baseUnits35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals first | exact main35Geom_ne_keys h | np35_fp_absurd

public theorem geomDictProg74_not_mem : geomDictProg74 128 ∉ baseUnits35 := by
  intro h
  simp only [baseUnits35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> np35_fp_absurd

public theorem setupDir34_not_setupDir35_of_ne {n : ℕ} {m : Mem (wordWidth 96 n)}
    (hne : BeyondImp034Param.p34Delta n ≠ p35Delta n) :
    ¬ (BeyondImp034Param.SetupDir34 m n ∧ SetupDir35 m n) := by
  rintro ⟨h34, h35⟩
  have a := h34.dir.2.2.2.1
  have b := h35.dir.2.2.2.1
  rw [a] at b
  have e := congrArg BitVec.toNat (Value.word.inj (Option.some.inj b))
  have h5 := p35Delta_lt_word n
  have h4 : BeyondImp034Param.p34Delta n < 2 ^ wordWidth 96 n :=
    lt_of_le_of_lt (BeyondImp035Param.p34Delta_le_p35Delta n) h5
  simp only [BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5] at e
  exact hne e

public theorem setupDir34X_not_setupDir35X_4097 {m : Mem (wordWidth 96 4097)} :
    ¬ (BeyondImp034Prefix.SetupDir34X m 4097 ∧ SetupDir35X m 4097) :=
  fun h ↦ setupDir34_not_setupDir35_4097 ⟨h.1.toSetupDir34, h.2.toSetupDir35⟩

public theorem not_keysEntry35_of_setupDir34_4097 {point : Spec.Input 4097}
    {m : Mem (wordWidth 96 4097)} (h34 : BeyondImp034Param.SetupDir34 m 4097) :
    ¬ KeysEntry35 point m ∧ ¬ ProduceEntry35 point m ∧ ¬ AllPairsEntry35 point m :=
  ⟨fun h ↦ setupDir34_not_setupDir35_4097 ⟨h34, h.setup.toSetupDir35⟩,
    fun h ↦ setupDir34_not_setupDir35_4097 ⟨h34, h.setup.toSetupDir35⟩,
    fun h ↦ setupDir34_not_setupDir35_4097 ⟨h34, h.setup.toSetupDir35⟩⟩

public theorem p34Delta_two_pow_168 : BeyondImp034Param.p34Delta (2 ^ 168) = 4096 :=
  le_antisymm (BeyondImp034Param.p34Delta_le_iff.mpr (by norm_num))
    (Nat.succ_le_of_lt (BeyondImp034Param.lt_p34Delta_iff.mpr (by norm_num)))

public theorem p35Delta_two_pow_168 : p35Delta (2 ^ 168) = 16384 :=
  le_antisymm (p35Delta_le_iff.mpr (by norm_num))
    (Nat.succ_le_of_lt (lt_p35Delta_iff.mpr (by norm_num)))

private theorem clog_two_pow_168 : Nat.clog 2 (2 ^ 168 + 2) ≤ 169 :=
  Nat.clog_le_of_le_pow (by norm_num)

public theorem main_branch_mismatch_two_pow_168 :
    smallFlag74 (2 ^ 168) (BeyondImp034Param.p34Delta (2 ^ 168)) = 0 ∧
    smallFlag74 (2 ^ 168) (p35Delta (2 ^ 168)) = 0 ∧
    BeyondImp034Param.p34Delta (2 ^ 168) ≠ p35Delta (2 ^ 168) := by
  have hc := clog_two_pow_168
  refine ⟨smallFlag74_eq_zero_iff.mpr ?_, smallFlag74_eq_zero_iff.mpr ?_, ?_⟩
  · rw [p34Delta_two_pow_168]; omega
  · rw [p35Delta_two_pow_168]; omega
  · rw [p34Delta_two_pow_168, p35Delta_two_pow_168]; decide

public theorem setupDir34_not_setupDir35_two_pow_168 {m : Mem (wordWidth 96 (2 ^ 168))} :
    ¬ (BeyondImp034Param.SetupDir34 m (2 ^ 168) ∧ SetupDir35 m (2 ^ 168)) :=
  setupDir34_not_setupDir35_of_ne main_branch_mismatch_two_pow_168.2.2

section selection

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)

public theorem sel35_f2_bEq (hf : L.pieceFlags ctx p = 2) (hb : L.pieceBdCount p = ctx.Δ) :
    p ∈ selected35 ctx L ∧ ¬ Small35 L ctx.Δ p := by
  rw [mem_selected35_iff_flag, small35_iff_flag, hf, hb]
  simp

public theorem sel35_f2_bLt (hf : L.pieceFlags ctx p = 2) (hb : L.pieceBdCount p < ctx.Δ) :
    p ∉ selected35 ctx L ∧ Small35 L ctx.Δ p := by
  rw [mem_selected35_iff_flag, small35_iff_flag, hf]
  have : ¬ ctx.Δ ≤ L.pieceBdCount p := by omega
  simp [this, hb]

public theorem sel35_f0_bGe (hf : L.pieceFlags ctx p = 0) (hb : ctx.Δ ≤ L.pieceBdCount p) :
    p ∉ selected35 ctx L ∧ ¬ Small35 L ctx.Δ p := by
  rw [mem_selected35_iff_flag, small35_iff_flag, hf]
  simp [hb]

public theorem sel35_f3 (hf : L.pieceFlags ctx p = 3) : p ∈ selected35 ctx L := by
  rw [mem_selected35_iff_flag, hf]
  split_ifs <;> omega

end selection

#print axioms baselineEntry35_mem
#print axioms baselineEntry35_closed
#print axioms main35Ctx_policy_check
#print axioms distinct35
#print axioms baseUnits35_length
#print axioms BaselineEntry35.setup_inv
#print axioms BaselineEntry35.keys_inv
#print axioms BaselineEntry35.produce_inv
#print axioms BaselineEntry35.sm_inv
#print axioms BaselineEntry35.pairs_inv
#print axioms BaselineEntry35.bfs_inv
#print axioms BaselineEntry35.row_inv
#print axioms BaselineEntry35.q5_inv
#print axioms setupDir35_of_produceFrame
#print axioms produce74_spec35
#print axioms produceEntry35_connected_spec
#print axioms produceEntry35_disconnected_returns
#print axioms produceEntry35_disconnected_unique
#print axioms produceEntry35_run
#print axioms produceEntry35_postOn
#print axioms produceEntry35_of_hyps
#print axioms keysEntry35_spec
#print axioms keysEntry35_of_hyps
#print axioms smEntryAt35_spec
#print axioms smEntryAt35_of_hyps
#print axioms allPairsEntry35_returns
#print axioms allPairsEntry35_of_hyps
#print axioms bfsEntryAt35_spec
#print axioms bfsEntryAt35_spec_main35Ctx
#print axioms bfsEntryAt35_of_hyps
#print axioms rowEntryAt35_spec
#print axioms rowEntryAt35_of_hyps
#print axioms q5EntryAt35_spec
#print axioms q5EntryAt35_of_hyps
#print axioms BaselineEntry35.setup_spec
#print axioms BaselineEntry35.keys_spec
#print axioms BaselineEntry35.produce_run
#print axioms BaselineEntry35.sm_spec
#print axioms BaselineEntry35.pairs_returns
#print axioms BaselineEntry35.bfs_spec
#print axioms BaselineEntry35.row_spec
#print axioms BaselineEntry35.q5_spec
#print axioms dict35
#print axioms main35Geom_units
#print axioms smBody35_unit
#print axioms main35Geom_vs_main74Geom
#print axioms baselineEntry35_not_main74Geom
#print axioms baselineEntry35_not_main35Geom
#print axioms main74Geom_not_mem
#print axioms main35Geom_not_mem
#print axioms geomDictProg74_not_mem
#print axioms setupDir34_not_setupDir35_of_ne
#print axioms setupDir34X_not_setupDir35X_4097
#print axioms not_keysEntry35_of_setupDir34_4097
#print axioms p34Delta_two_pow_168
#print axioms p35Delta_two_pow_168
#print axioms main_branch_mismatch_two_pow_168
#print axioms setupDir34_not_setupDir35_two_pow_168
#print axioms sel35_f2_bEq
#print axioms sel35_f2_bLt
#print axioms sel35_f0_bGe
#print axioms sel35_f3

end UDG.Ram
