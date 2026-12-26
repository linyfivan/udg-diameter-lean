module

public import BeyondImp036NPCatalogueAudit
public import BeyondImp037PrefixAudit

set_option autoImplicit false

namespace UDG.Ram

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags BeyondImp036Param BeyondImp036Prefix BeyondImp037Param
  BeyondImp037SmallTree UDG.Spec

@[expose] public def baseUnits37 : List Stmt :=
  [setup74Program 128 128,
   geomKeys74 128,
   produce74,
   smallInside74,
   allPairs74 bfs74,
   bfs74,
   rowReport bfs74 128,
   q5TypedPiece74]

public theorem baseUnits37_eq_set :
    baseUnits35[3]? = some smPiece ∧ baseUnits37 = baseUnits35.set 3 smallInside74 :=
  ⟨rfl, rfl⟩

public theorem baseUnits37_length : baseUnits37.length = 8 := rfl

public theorem distinct37 : (baseUnits37.map Stmt.fingerprint).Nodup := by
  decide +kernel

public structure KeysEntry37 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir37X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))

public structure ProduceEntry37 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  setup : SetupDir37X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  main : smallFlag74 n (p37Delta n) = 0

@[expose] public def InsideEntry37 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (p : Fin L.count), InsideEntryAt37 point m L p

public structure AllPairsEntry37 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir37X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  early : smallFlag74 n (p37Delta n) ≠ 0

public structure BfsEntryAt37 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n (p37Delta n)
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74
    (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n,
    Holds m (bfsSeed74 n + u) (mask u)

@[expose] public def BfsEntry37 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ),
    BfsEntryAt37 point m mask k

public structure RowEntryAt37 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool) : Prop where
  st : Static74 m (main37Ctx point L) L
  ready : BfsReady74 (main37Ctx point L).point m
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

@[expose] public def RowEntry37 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAt37 point m L c P r k lo hi nbr

public structure Q5EntryAt37 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count)
    (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < (main37Ctx point L).σ
  hp : p ∈ BeyondImp035Partition.selected35 (main37Ctx point L) L
  st : Static74 m (main37Ctx point L) L
  src : RowList74 m (slotBase74 n 1)
    (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p,
    CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u,
      x.2 ≤ (pieceGround74 (main37Ctx point L) L p).card
  stored : ∀ u ∈ L.piece p,
    LocalRuns ord (pieceGround74 (main37Ctx point L) L p)
      (prev p u) (rowS u)
  scratch : PieceScratch74 (main37Ctx point L) L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74
    (pieceGround74 (main37Ctx point L) L p).card

@[expose] public def Q5Entry37 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAt37 point m L i p ord prev rowS

public inductive BaselineEntry37 {n : ℕ} (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory →
      BaselineEntry37 point (setup74Program 128 128) σ
  | keys {σ : Store (wordWidth 96 n)} :
      KeysEntry37 point σ.memory →
      BaselineEntry37 point (geomKeys74 128) σ
  | produce {σ : Store (wordWidth 96 n)} :
      ProduceEntry37 point σ.memory →
      BaselineEntry37 point produce74 σ
  | inside {σ : Store (wordWidth 96 n)} :
      InsideEntry37 point σ.memory →
      BaselineEntry37 point smallInside74 σ
  | pairs {σ : Store (wordWidth 96 n)} :
      AllPairsEntry37 point σ.memory →
      BaselineEntry37 point (allPairs74 bfs74) σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry37 point σ.memory →
      BaselineEntry37 point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry37 point σ.memory →
      BaselineEntry37 point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry37 point σ.memory →
      BaselineEntry37 point q5TypedPiece74 σ

public theorem baselineEntry37_mem {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry37 point st σ) : st ∈ baseUnits37 := by
  cases h <;> simp [baseUnits37]

public theorem baselineEntry37_closed {n : ℕ}
    (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits37 (BaselineEntry37 point) := by
  intro st σ h
  cases h <;> simp [baseUnits37]

public theorem main37Ctx_policy_check {n : ℕ}
    (point : Spec.Input n) (L : StaticData74 n) :
    (main37Ctx point L).Δ = p37Delta n ∧
    (main37Ctx point L).point =
      (fun i ↦ halfCoordinates (point i)) :=
  ⟨rfl, rfl⟩

public theorem insideRule37_baselineEntry37 {n : ℕ} (point : Spec.Input n) :
    BeyondImp037NPSmallSafe.InsideRule37 point (BaselineEntry37 point) :=
  fun _ L p h ↦ .inside ⟨L, p, h⟩

private theorem ne_of_fp37 {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp37_setup :
    (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp37_keys :
    (geomKeys74 128).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp37_produce :
    produce74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 193)] := by
  decide +kernel
private theorem fp37_inside :
    smallInside74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 1, 1)] := by
  decide +kernel
private theorem fp37_pairs :
    (allPairs74 bfs74).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 176)] := by
  decide +kernel
private theorem fp37_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp37_row :
    (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp37_q5 :
    q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel
private theorem fp37_sm : smPiece.fingerprint = [(1, 7, 180), (2, 0, 7), (1, 7, 160)] := by
  decide +kernel
private theorem fp37_smPiece37 :
    BeyondImp037SmPiece.smPiece37.fingerprint = [(1, 7, 180), (2, 0, 7), (1, 7, 160)] := by
  decide +kernel
private theorem fp37_small37 :
    BeyondImp037NPSmallSafe.small37.fingerprint = [(1, 7, 204), (2, 0, 7), (1, 7, 176)] := by
  decide +kernel
private theorem fp37_geom : main74Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp37_geom35 :
    main35Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp37_geom37 :
    BeyondImp037Prefix.main37Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp37_prefix37 :
    BeyondImp037Prefix.main37Prefix.fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel

local macro "np37_fp_absurd" : tactic => `(tactic|
  exact absurd ‹_ = _› (ne_of_fp37 (by
    simp only [fp37_setup, fp37_keys, fp37_produce, fp37_inside, fp37_pairs, fp37_bfs, fp37_row,
      fp37_q5, fp37_sm, fp37_smPiece37, fp37_small37, fp37_geom, fp37_geom35, fp37_geom37,
      fp37_prefix37]
    decide)))

local macro "np37_inv" : tactic => `(tactic| (cases ‹BaselineEntry37 _ _ _› <;>
  first | assumption | np37_fp_absurd))

section inversion

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry37.setup_inv (h : BaselineEntry37 point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  np37_inv

public theorem BaselineEntry37.keys_inv (h : BaselineEntry37 point (geomKeys74 128) σ) :
    KeysEntry37 point σ.memory := by
  generalize hu : geomKeys74 128 = u at h
  np37_inv

public theorem BaselineEntry37.produce_inv (h : BaselineEntry37 point produce74 σ) :
    ProduceEntry37 point σ.memory := by
  generalize hu : produce74 = u at h
  np37_inv

public theorem BaselineEntry37.inside_inv (h : BaselineEntry37 point smallInside74 σ) :
    InsideEntry37 point σ.memory := by
  generalize hu : smallInside74 = u at h
  np37_inv

public theorem BaselineEntry37.pairs_inv (h : BaselineEntry37 point (allPairs74 bfs74) σ) :
    AllPairsEntry37 point σ.memory := by
  generalize hu : allPairs74 bfs74 = u at h
  np37_inv

public theorem BaselineEntry37.bfs_inv (h : BaselineEntry37 point bfs74 σ) :
    BfsEntry37 point σ.memory := by
  generalize hu : bfs74 = u at h
  np37_inv

public theorem BaselineEntry37.row_inv (h : BaselineEntry37 point (rowReport bfs74 128) σ) :
    RowEntry37 point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  np37_inv

public theorem BaselineEntry37.q5_inv (h : BaselineEntry37 point q5TypedPiece74 σ) :
    Q5Entry37 point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  np37_inv

end inversion

section Produce

variable {n : ℕ} {point : Spec.Input n}

public theorem produceEntry37_connected_spec {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry37 point m) (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main37Ctx point L) L ∧
      BfsReady74 (main37Ctx point L).point m' ∧
      L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ BeyondImp037Ledger.produceSteps37 n :=
  BeyondImp037Prefix.produce74_spec37 point h.setup.toSetupDir37 h.input h.ready h.main conn

public theorem produceEntry37_disconnected_returns {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry37 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds (p37t_main_pos h.main) point 0
    (p37Delta n) h.setup.dir h.input h.ready disc tape c σ hσ
  refine ⟨k, ?_, hk⟩
  unfold produce74 produce74Front
  exact Exec.seqReturned (Exec.seqReturned e)

public theorem produceEntry37_disconnected_unique {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry37 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    {tape : BitTape} {c k : ℕ} {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m)
    {out : Outcome (wordWidth 96 n)} (run : Exec tape produce74 σ c k out) :
    out = .returned (UDG.Spec.exactDiameter point) ∧ k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k₀, e, hk⟩ := produceEntry37_disconnected_returns h disc tape c σ hσ
  obtain ⟨rfl, rfl⟩ := e.deterministic run
  exact ⟨rfl, hk⟩

public theorem produceEntry37_run {σ : Store (wordWidth 96 n)}
    (h : ProduceEntry37 point σ.memory) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main37Ctx point L) L ∧
        BfsReady74 (main37Ctx point L).point σ'.memory ∧
        L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ BeyondImp037Ledger.produceSteps37 n) := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · obtain ⟨k, σ', run, L, st, rd, hB, fr, hk⟩ :=
      produceEntry37_connected_spec h conn tape c σ rfl
    exact .inr ⟨conn, k, σ', L, run, st, rd, hB, fr, hk⟩
  · exact .inl ⟨conn, produceEntry37_disconnected_returns h conn tape c σ rfl⟩

public theorem produceEntry37_postOn {m : Mem (wordWidth 96 n)} (h : ProduceEntry37 point m) :
    PostOn produce74 m fun m' ↦ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ L : StaticData74 n, Static74 m' (main37Ctx point L) L ∧
        BfsReady74 (main37Ctx point L).point m' ∧
        L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) m m' := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · exact (PostOn.of_memSpec (produceEntry37_connected_spec h conn)).mono
      fun m' ⟨_, L, st, rd, hB, fr, _⟩ ↦ ⟨conn, L, st, rd, hB, fr⟩
  · intro tape c σ k σ' c' hm run
    obtain ⟨e, -⟩ := produceEntry37_disconnected_unique h conn hm run
    cases e

public theorem produceEntry37_of_hyps {m : Mem (wordWidth 96 n)} (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p37Delta n) = 0) : ProduceEntry37 point m :=
  ⟨setup, input, ready, main⟩

end Produce

section adequacy

variable {n : ℕ} {point : Spec.Input n}

public theorem keysEntry37_spec {m : Mem (wordWidth 96 n)} (h : KeysEntry37 point m) :
    MemSpec (geomKeys74 128) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m' ∧ k ≤ 145 * (n + 1) :=
  geomKeys74_spec_word (C := 128) (by norm_num) h.setup.dir h.input

public theorem keysEntry37_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    KeysEntry37 point m :=
  ⟨hn, setup, input⟩

public theorem insideEntryAt37_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} (h : InsideEntryAt37 point m L p) :
    MemSpec smallInside74 m fun c m' ↦
      (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
        Holds m' (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
          (L.inDist (main37Ctx point L).graph p (siMember L p ha) (siMember L p hb))) ∧
      FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
        (segBase n 27 + 9 * (n + 1) ≤ x ∧
          x < segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card)) m m' ∧
      c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 +
        68 * (L.piece p).card + 109 :=
  (insideEntry37_adequate h).2.2

public theorem insideEntryAt37_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    (p : Fin L.count) (st : Static74 m (main37Ctx point L) L)
    (small : Small35 L (p37Delta n) p) (c128 : Holds m 128 p)
    (c129 : Holds m 129 (segBase n 27 + 9 * (n + 1))) : InsideEntryAt37 point m L p :=
  ⟨st, small, c128, c129⟩

public theorem allPairsEntry37_returns {m : Mem (wordWidth 96 n)} (h : AllPairsEntry37 point m)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairs74_exactDiameter bfs74_seeds point 0 (p37Delta n) h.setup.dir h.input h.ready tape c σ hσ

public theorem allPairsEntry37_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir37X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (early : smallFlag74 n (p37Delta n) ≠ 0) : AllPairsEntry37 point m :=
  ⟨hn, setup, input, ready, early⟩

public theorem bfsEntryAt37_spec {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAt37 point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p37Delta n) :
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

public theorem bfsEntryAt37_spec_main37Ctx {m : Mem (wordWidth 96 n)}
    {mask : Fin n → ℕ} {k : ℕ} (h : BfsEntryAt37 point m mask k) (L : StaticData74 n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main37Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n :=
  bfsEntryAt37_spec h (main37Ctx point L) (main37Ctx_policy_check point L).2
    (main37Ctx_policy_check point L).1

public theorem bfsEntryAt37_of_hyps (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p37Delta n)
    {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ} {k : ℕ}
    (hk : k < 2 ^ wordWidth 96 n) (markLe : ∀ u, mask u ≤ 2) (dir : Dir74 m n ctx.Δ)
    (inp : InputAt m (regionBase n .input) ctx.point) (ready : BfsReady74 ctx.point m)
    (depth : Holds m (bfsDepth74 n) k) (marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)) :
    BfsEntryAt37 point m mask k := by
  rw [hpt] at inp ready
  rw [hΔ] at dir
  exact ⟨hk, markLe, dir, inp, ready, depth, marks⟩

public theorem rowEntryAt37_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} (h : RowEntryAt37 point m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow (main37Ctx point L) nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 (main37Ctx point L).point m' ∧ Static74 m' (main37Ctx point L) L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAt37_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m (main37Ctx point L) L) (ready : BfsReady74 (main37Ctx point L).point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAt37 point m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

public theorem q5EntryAt37_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAt37 point m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) (main37Ctx point L) L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' (main37Ctx point L) L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  BeyondImp035Step5.grow74Step5TypedAny_spec rep Cpos C1pos lin T cU (main37Ctx point L) L i p
    ord prev rowS m h.npos h.hi h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

public theorem q5EntryAt37_of_hyps {L : StaticData74 n} (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hi : i < (main37Ctx point L).σ)
    (hp : p ∈ BeyondImp035Partition.selected35 (main37Ctx point L) L)
    (st : Static74 m (main37Ctx point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
      ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (main37Ctx point L) L p).card)
    (stored : ∀ u ∈ L.piece p,
      LocalRuns ord (pieceGround74 (main37Ctx point L) L p) (prev p u) (rowS u))
    (scratch : PieceScratch74 (main37Ctx point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (main37Ctx point L) L p).card) :
    Q5EntryAt37 point m L i p ord prev rowS :=
  ⟨npos, hi, hp, st, src, canon, stored, scratch, c178, c182, c175⟩

end adequacy

section catalogue

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry37.setup_spec
    (h : BaselineEntry37 point (setup74Program 128 128) σ) :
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

public theorem BaselineEntry37.keys_spec (h : BaselineEntry37 point (geomKeys74 128) σ) :
    MemSpec (geomKeys74 128) σ.memory fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n σ.memory m' ∧ k ≤ 145 * (n + 1) :=
  keysEntry37_spec h.keys_inv

public theorem BaselineEntry37.produce_run (h : BaselineEntry37 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main37Ctx point L) L ∧
        BfsReady74 (main37Ctx point L).point σ'.memory ∧
        L.B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ BeyondImp037Ledger.produceSteps37 n) :=
  produceEntry37_run h.produce_inv tape c

public theorem BaselineEntry37.inside_spec (h : BaselineEntry37 point smallInside74 σ) :
    ∃ (L : StaticData74 n) (p : Fin L.count),
      MemSpec smallInside74 σ.memory fun c m' ↦
        (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
          Holds m' (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
            (L.inDist (main37Ctx point L).graph p (siMember L p ha) (siMember L p hb))) ∧
        FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
          (segBase n 27 + 9 * (n + 1) ≤ x ∧
            x < segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card)) σ.memory m' ∧
        c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 +
          68 * (L.piece p).card + 109 := by
  obtain ⟨L, p, e⟩ := h.inside_inv
  exact ⟨L, p, insideEntryAt37_spec e⟩

public theorem BaselineEntry37.pairs_returns (h : BaselineEntry37 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairsEntry37_returns h.pairs_inv tape c σ rfl

public theorem BaselineEntry37.bfs_spec (h : BaselineEntry37 point bfs74 σ) (L : StaticData74 n) :
    ∃ (mask : Fin n → ℕ) (k : ℕ), MemSpec bfs74 σ.memory fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main37Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) σ.memory m' ∧
      Same low74Query cstackBase σ.memory m' ∧
      Same (seg n) (bfsDist74 n) σ.memory m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) σ.memory m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact ⟨mask, k, bfsEntryAt37_spec_main37Ctx e L⟩

public theorem BaselineEntry37.row_spec (h : BaselineEntry37 point (rowReport bfs74 128) σ) :
    ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
      MemSpec (rowReport bfs74 128) σ.memory fun k' m' ↦
        PositionWords P ((List.finRange n).map fun u ↦
          (reportedRow (main37Ctx point L) nbr lo hi k c u).toNat) m' ∧
        Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
        BfsReady74 (main37Ctx point L).point m' ∧ Static74 m' (main37Ctx point L) L ∧
        FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
          (256 ≤ i ∧ i < seg n) ∨
          (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
          σ.memory m' ∧
        k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  exact ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt37_spec e⟩

public theorem BaselineEntry37.q5_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    (h : BaselineEntry37 point q5TypedPiece74 σ) :
    ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
      (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
      MemSpec q5TypedPiece74 σ.memory fun k m' ↦ ∃ q : Q5Run74 n,
        q.Ok (queryConsts74 T C C1 ε n cU) (main37Ctx point L) L prev ord (i + 1) p
          (∑ u ∈ L.piece p, (rowS u).length) ∧
        RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
        Static74 m' (main37Ctx point L) L ∧
        FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
          (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
          (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
          (regionBase n .query ≤ a ∧ a < segBase n 27)) σ.memory m' ∧
        k ≤ q.cost + q5TypedGlue74 := by
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact ⟨L, i, p, ord, prev, rowS, q5EntryAt37_spec rep Cpos C1pos lin T cU e⟩

end catalogue

public theorem dict37 {n : ℕ} {point : Spec.Input n}
    {m : Mem (wordWidth 96 n)}
    (h : KeysEntry37 point m)
    (ok : geomSpanOk74 (fun i ↦ halfCoordinates (point i)))
    (keys : ∀ v : Fin n,
      Holds m (bfsPrivate74 n + bp74Spare n + v)
        (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) :
    SafeAtG (BaselineEntry37 point) (geomDictProg74 128) m :=
  SafeAtG.of_realFree_memSpec (by decide +kernel)
    (geomDictProg74_spec (C := 128) h.pos (by norm_num)
      h.setup.dir ok keys)

section SmallSafe

variable {n : ℕ} {point : Spec.Input n} {L : StaticData74 n}

public theorem smPiece37_safe37 {m : Mem (wordWidth 96 n)}
    (h : Static74 m (main37Ctx point L) L) (p : Fin L.count)
    (hs : Small35 L (p37Delta n) p) (hsq : p37Delta n ^ 2 ≤ n)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) :
    SafeAtG (BaselineEntry37 point) BeyondImp037SmPiece.smPiece37 m :=
  BeyondImp037NPSmallSafe.smPiece37_safe (insideRule37_baselineEntry37 point) h p hs hsq c180 c177
    c178 c179

public theorem small37_safe37 {m : Mem (wordWidth 96 n)} {e0 : ℕ}
    (h : Static74 m (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    SafeAtG (BaselineEntry37 point) BeyondImp037NPSmallSafe.small37 m :=
  BeyondImp037NPSmallSafe.small37_safe (insideRule37_baselineEntry37 point) h hmain c208 he

public theorem body37Tail_safe37 {m5 : Mem (wordWidth 96 n)}
    (static5 : Static74 m5 (main37Ctx point L) L) (main : smallFlag74 n (p37Delta n) = 0) :
    SafeAtG (BaselineEntry37 point)
      (.seq (copyWordCell dir74E dir74Ans) (.seq BeyondImp037Small.small37 sampler74Prologue)) m5 :=
  BeyondImp037Prefix.body37Tail_safe (insideRule37_baselineEntry37 point) static5 main

end SmallSafe

private theorem main74Geom_ne_keys37 : main74Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main74Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main35Geom_ne_keys37 : main35Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main35Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main37Geom_ne_keys37 : BeyondImp037Prefix.main37Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [BeyondImp037Prefix.main37Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main37Prefix_ne_setup : BeyondImp037Prefix.main37Prefix ≠ setup74Program 128 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [BeyondImp037Prefix.main37Prefix, Stmt.seq.sizeOf_spec] at this
  omega

section notUnits

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem baselineEntry37_not_smPiece : ¬ BaselineEntry37 point smPiece σ := by
  intro h
  generalize hu : smPiece = u at h
  cases h <;> np37_fp_absurd

public theorem baselineEntry37_not_smPiece37 :
    ¬ BaselineEntry37 point BeyondImp037SmPiece.smPiece37 σ := by
  intro h
  generalize hu : BeyondImp037SmPiece.smPiece37 = u at h
  cases h <;> np37_fp_absurd

public theorem baselineEntry37_not_small37 :
    ¬ BaselineEntry37 point BeyondImp037NPSmallSafe.small37 σ := by
  intro h
  generalize hu : BeyondImp037NPSmallSafe.small37 = u at h
  cases h <;> np37_fp_absurd

public theorem baselineEntry37_not_main74Geom : ¬ BaselineEntry37 point main74Geom σ := by
  intro h
  generalize hu : main74Geom = u at h
  cases h
  case keys => exact main74Geom_ne_keys37 hu
  all_goals np37_fp_absurd

public theorem baselineEntry37_not_main35Geom : ¬ BaselineEntry37 point main35Geom σ := by
  intro h
  generalize hu : main35Geom = u at h
  cases h
  case keys => exact main35Geom_ne_keys37 hu
  all_goals np37_fp_absurd

public theorem baselineEntry37_not_main37Geom :
    ¬ BaselineEntry37 point BeyondImp037Prefix.main37Geom σ := by
  intro h
  generalize hu : BeyondImp037Prefix.main37Geom = u at h
  cases h
  case keys => exact main37Geom_ne_keys37 hu
  all_goals np37_fp_absurd

public theorem baselineEntry37_not_main37Prefix :
    ¬ BaselineEntry37 point BeyondImp037Prefix.main37Prefix σ := by
  intro h
  generalize hu : BeyondImp037Prefix.main37Prefix = u at h
  cases h
  case setup => exact main37Prefix_ne_setup hu
  all_goals np37_fp_absurd

end notUnits

public theorem smPiece_not_mem37 : smPiece ∉ baseUnits37 := by
  intro h
  simp only [baseUnits37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals np37_fp_absurd

public theorem main37Prefix_not_mem : BeyondImp037Prefix.main37Prefix ∉ baseUnits37 := by
  intro h
  simp only [baseUnits37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals first | exact main37Prefix_ne_setup h | np37_fp_absurd

public theorem dir74_36_not_37_of_ne {n : ℕ} {m : Mem (wordWidth 96 n)}
    (hne : p36Delta n ≠ p37Delta n) : ¬ (Dir74 m n (p36Delta n) ∧ Dir74 m n (p37Delta n)) :=
  fun ⟨a, b⟩ ↦ hne (dir74_delta_eq a b (p36Delta_lt_word n) (p37Delta_lt_word n))

public theorem setupDir36_not_setupDir37_of_ne {n : ℕ} {m : Mem (wordWidth 96 n)}
    (hne : p36Delta n ≠ p37Delta n) : ¬ (SetupDir36 m n ∧ SetupDir37 m n) :=
  fun ⟨a, b⟩ ↦ dir74_36_not_37_of_ne hne ⟨a.dir, b.dir⟩

public theorem static74_36_not_37_of_ne {n : ℕ} {point : Spec.Input n} {m : Mem (wordWidth 96 n)}
    {L L' : StaticData74 n} (hne : p36Delta n ≠ p37Delta n) :
    ¬ (Static74 m (main36Ctx point L) L ∧ Static74 m (main37Ctx point L') L') :=
  fun ⟨a, b⟩ ↦ dir74_36_not_37_of_ne hne ⟨a.dirs.dir, b.dirs.dir⟩

public theorem smEntry36_not_insideEntry37_of_ne {n : ℕ} {point : Spec.Input n}
    {m : Mem (wordWidth 96 n)} (hne : p36Delta n ≠ p37Delta n) :
    SmEntry36 point m → ¬ InsideEntry37 point m := by
  rintro ⟨L, p, a, e⟩ ⟨L', p', e'⟩
  exact static74_36_not_37_of_ne hne ⟨e.st, e'.st⟩

public theorem baselineEntry36_not_baselineEntry37_of_ne {n : ℕ} {point : Spec.Input n}
    {st : Stmt} {σ : Store (wordWidth 96 n)} (hne : p36Delta n ≠ p37Delta n)
    (hst : st ≠ setup74Program 128 128) (h36 : BaselineEntry36 point st σ) :
    ¬ BaselineEntry37 point st σ := by
  intro h37
  cases h36 with
  | setup _ => exact hst rfl
  | keys e => exact dir74_36_not_37_of_ne hne ⟨e.setup.dir, h37.keys_inv.setup.dir⟩
  | produce e => exact dir74_36_not_37_of_ne hne ⟨e.setup.dir, h37.produce_inv.setup.dir⟩
  | sm _ => exact baselineEntry37_not_smPiece h37
  | pairs e => exact dir74_36_not_37_of_ne hne ⟨e.setup.dir, h37.pairs_inv.setup.dir⟩
  | bfs e =>
    obtain ⟨mask, k, e⟩ := e
    obtain ⟨mask', k', e'⟩ := h37.bfs_inv
    exact dir74_36_not_37_of_ne hne ⟨e.dir, e'.dir⟩
  | row e =>
    obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := e
    obtain ⟨L', c', P', r', k', lo', hi', nbr', e'⟩ := h37.row_inv
    exact static74_36_not_37_of_ne hne ⟨e.st, e'.st⟩
  | q5 e =>
    obtain ⟨L, i, p, ord, prev, rowS, e⟩ := e
    obtain ⟨L', i', p', ord', prev', rowS', e'⟩ := h37.q5_inv
    exact static74_36_not_37_of_ne hne ⟨e.st, e'.st⟩

public theorem setupDir36X_not_setupDir37X_513 {m : Mem (wordWidth 96 513)} :
    ¬ (SetupDir36X m 513 ∧ SetupDir37X m 513) :=
  fun h ↦ setupDir36_not_setupDir37_513 ⟨h.1.toSetupDir36, h.2.toSetupDir37⟩

public theorem not_entry37_of_setupDir36_513 {point : Spec.Input 513}
    {m : Mem (wordWidth 96 513)} (h36 : SetupDir36 m 513) :
    ¬ KeysEntry37 point m ∧ ¬ ProduceEntry37 point m ∧ ¬ AllPairsEntry37 point m :=
  ⟨fun h ↦ setupDir36_not_setupDir37_513 ⟨h36, h.setup.toSetupDir37⟩,
    fun h ↦ setupDir36_not_setupDir37_513 ⟨h36, h.setup.toSetupDir37⟩,
    fun h ↦ setupDir36_not_setupDir37_513 ⟨h36, h.setup.toSetupDir37⟩⟩

public theorem baselineEntry36_not_baselineEntry37_513 {point : Spec.Input 513} {st : Stmt}
    {σ : Store (wordWidth 96 513)} (hst : st ≠ setup74Program 128 128)
    (h36 : BaselineEntry36 point st σ) : ¬ BaselineEntry37 point st σ :=
  baselineEntry36_not_baselineEntry37_of_ne p36Delta_ne_p37Delta_513 hst h36

section flag

variable {n : ℕ} {point : Spec.Input n}

public theorem not_allPairsEntry37_of_gt {m : Mem (wordWidth 96 n)} (hn : 2448 ^ 9 < n) :
    ¬ AllPairsEntry37 point m :=
  fun h ↦ h.early (p37t_main_iff.mpr hn)

public theorem not_produceEntry37_of_le {m : Mem (wordWidth 96 n)} (hn : n ≤ 2448 ^ 9) :
    ¬ ProduceEntry37 point m := by
  intro h
  have := p37t_main_iff.mp h.main
  omega

public theorem baselineEntry37_not_pairs_of_gt {σ : Store (wordWidth 96 n)} (hn : 2448 ^ 9 < n) :
    ¬ BaselineEntry37 point (allPairs74 bfs74) σ :=
  fun h ↦ not_allPairsEntry37_of_gt hn h.pairs_inv

public theorem baselineEntry37_not_produce_of_le {σ : Store (wordWidth 96 n)}
    (hn : n ≤ 2448 ^ 9) : ¬ BaselineEntry37 point produce74 σ :=
  fun h ↦ not_produceEntry37_of_le hn h.produce_inv

end flag

public theorem p36Delta_ne_p37Delta_2448_pow_succ :
    p36Delta (2448 ^ 9 + 1) ≠ p37Delta (2448 ^ 9 + 1) := by
  have hd : p36Delta (2448 ^ 9 + 1) ≤ 2048 := p36Delta_le_iff.mpr (by norm_num)
  rw [p37Delta_2448_pow_succ]
  omega

public theorem not_produceEntry36_2448_pow_succ {point : Spec.Input (2448 ^ 9 + 1)}
    {m : Mem (wordWidth 96 (2448 ^ 9 + 1))} : ¬ ProduceEntry36 point m := by
  intro h
  have := h.main
  rw [flag_mismatch_2448_pow_succ.2] at this
  exact one_ne_zero this

public theorem policy_mismatch_2448_pow_succ {point : Spec.Input (2448 ^ 9 + 1)}
    {m : Mem (wordWidth 96 (2448 ^ 9 + 1))} :
    ¬ ProduceEntry36 point m ∧ ¬ AllPairsEntry37 point m ∧
    (SmEntry36 point m → ¬ InsideEntry37 point m) ∧
    (∀ {st : Stmt} {σ : Store (wordWidth 96 (2448 ^ 9 + 1))}, st ≠ setup74Program 128 128 →
      BaselineEntry36 point st σ → ¬ BaselineEntry37 point st σ) :=
  ⟨not_produceEntry36_2448_pow_succ, not_allPairsEntry37_of_gt (by omega),
    smEntry36_not_insideEntry37_of_ne p36Delta_ne_p37Delta_2448_pow_succ,
    fun hst h36 ↦ baselineEntry36_not_baselineEntry37_of_ne p36Delta_ne_p37Delta_2448_pow_succ
      hst h36⟩

public theorem p36Delta_ne_p37Delta_two_pow_120 : p36Delta (2 ^ 120) ≠ p37Delta (2 ^ 120) := by
  rw [p36Delta_lt_p37Delta_two_pow_120.1, p36Delta_lt_p37Delta_two_pow_120.2]; decide

public theorem flags_two_pow_120_37 :
    smallFlag74 (2 ^ 120) (p36Delta (2 ^ 120)) = 0 ∧
      smallFlag74 (2 ^ 120) (p37Delta (2 ^ 120)) = 0 :=
  ⟨flag_mismatch_two_pow_120.1, p37t_smallFlag_of_threshold le_rfl⟩

public theorem not_allPairsEntry37_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {m : Mem (wordWidth 96 (2 ^ 120))} : ¬ AllPairsEntry37 point m :=
  not_allPairsEntry37_of_gt p37t_2448_pow_lt_p37tN0

public theorem policy_mismatch_two_pow_120_37 {point : Spec.Input (2 ^ 120)}
    {m : Mem (wordWidth 96 (2 ^ 120))} :
    ¬ AllPairsEntry37 point m ∧
    (SmEntry36 point m → ¬ InsideEntry37 point m) ∧
    (∀ {st : Stmt} {σ : Store (wordWidth 96 (2 ^ 120))}, st ≠ setup74Program 128 128 →
      BaselineEntry36 point st σ → ¬ BaselineEntry37 point st σ) :=
  ⟨not_allPairsEntry37_two_pow_120,
    smEntry36_not_insideEntry37_of_ne p36Delta_ne_p37Delta_two_pow_120,
    fun hst h36 ↦ baselineEntry36_not_baselineEntry37_of_ne p36Delta_ne_p37Delta_two_pow_120
      hst h36⟩

#print axioms baseUnits37_eq_set
#print axioms baseUnits37_length
#print axioms distinct37
#print axioms baselineEntry37_mem
#print axioms baselineEntry37_closed
#print axioms main37Ctx_policy_check
#print axioms insideRule37_baselineEntry37
#print axioms BaselineEntry37.setup_inv
#print axioms BaselineEntry37.keys_inv
#print axioms BaselineEntry37.produce_inv
#print axioms BaselineEntry37.inside_inv
#print axioms BaselineEntry37.pairs_inv
#print axioms BaselineEntry37.bfs_inv
#print axioms BaselineEntry37.row_inv
#print axioms BaselineEntry37.q5_inv
#print axioms produceEntry37_connected_spec
#print axioms produceEntry37_disconnected_returns
#print axioms produceEntry37_disconnected_unique
#print axioms produceEntry37_run
#print axioms produceEntry37_postOn
#print axioms produceEntry37_of_hyps
#print axioms keysEntry37_spec
#print axioms keysEntry37_of_hyps
#print axioms insideEntryAt37_spec
#print axioms insideEntryAt37_of_hyps
#print axioms allPairsEntry37_returns
#print axioms allPairsEntry37_of_hyps
#print axioms bfsEntryAt37_spec
#print axioms bfsEntryAt37_spec_main37Ctx
#print axioms bfsEntryAt37_of_hyps
#print axioms rowEntryAt37_spec
#print axioms rowEntryAt37_of_hyps
#print axioms q5EntryAt37_spec
#print axioms q5EntryAt37_of_hyps
#print axioms BaselineEntry37.setup_spec
#print axioms BaselineEntry37.keys_spec
#print axioms BaselineEntry37.produce_run
#print axioms BaselineEntry37.inside_spec
#print axioms BaselineEntry37.pairs_returns
#print axioms BaselineEntry37.bfs_spec
#print axioms BaselineEntry37.row_spec
#print axioms BaselineEntry37.q5_spec
#print axioms dict37
#print axioms smPiece37_safe37
#print axioms small37_safe37
#print axioms body37Tail_safe37
#print axioms baselineEntry37_not_smPiece
#print axioms baselineEntry37_not_smPiece37
#print axioms baselineEntry37_not_small37
#print axioms baselineEntry37_not_main74Geom
#print axioms baselineEntry37_not_main35Geom
#print axioms baselineEntry37_not_main37Geom
#print axioms baselineEntry37_not_main37Prefix
#print axioms smPiece_not_mem37
#print axioms main37Prefix_not_mem
#print axioms dir74_36_not_37_of_ne
#print axioms setupDir36_not_setupDir37_of_ne
#print axioms static74_36_not_37_of_ne
#print axioms smEntry36_not_insideEntry37_of_ne
#print axioms baselineEntry36_not_baselineEntry37_of_ne
#print axioms setupDir36X_not_setupDir37X_513
#print axioms not_entry37_of_setupDir36_513
#print axioms baselineEntry36_not_baselineEntry37_513
#print axioms not_allPairsEntry37_of_gt
#print axioms not_produceEntry37_of_le
#print axioms baselineEntry37_not_pairs_of_gt
#print axioms baselineEntry37_not_produce_of_le
#print axioms p36Delta_ne_p37Delta_2448_pow_succ
#print axioms not_produceEntry36_2448_pow_succ
#print axioms policy_mismatch_2448_pow_succ
#print axioms p36Delta_ne_p37Delta_two_pow_120
#print axioms flags_two_pow_120_37
#print axioms not_allPairsEntry37_two_pow_120
#print axioms policy_mismatch_two_pow_120_37

end UDG.Ram
