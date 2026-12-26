module

public import BeyondImp035NPCatalogueAudit
public import BeyondImp036PrefixAudit

set_option autoImplicit false

namespace UDG.Ram

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags BeyondImp036Param BeyondImp036Prefix UDG.Spec

public structure KeysEntry36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir36X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))

public structure ProduceEntry36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  setup : SetupDir36X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  main : smallFlag74 n (p36Delta n) = 0

public structure SmEntryAt36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n)
    (p : Fin L.count) (a : ℕ) : Prop where
  st : Static74 m (main36Ctx point L) L
  small : Small35 L (p36Delta n) p
  c180 : Holds m 180 p
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c208 : Holds m 208 a
  fits : a < 2 ^ wordWidth 96 n

@[expose] public def SmEntry36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (p : Fin L.count) (a : ℕ),
    SmEntryAt36 point m L p a

public structure AllPairsEntry36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir36X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  early : smallFlag74 n (p36Delta n) ≠ 0

public structure BfsEntryAt36 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n (p36Delta n)
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74
    (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n,
    Holds m (bfsSeed74 n + u) (mask u)

@[expose] public def BfsEntry36 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ),
    BfsEntryAt36 point m mask k

public structure RowEntryAt36 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool) : Prop where
  st : Static74 m (main36Ctx point L) L
  ready : BfsReady74 (main36Ctx point L).point m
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

@[expose] public def RowEntry36 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAt36 point m L c P r k lo hi nbr

public structure Q5EntryAt36 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count)
    (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < (main36Ctx point L).σ
  hp : p ∈ BeyondImp035Partition.selected35 (main36Ctx point L) L
  st : Static74 m (main36Ctx point L) L
  src : RowList74 m (slotBase74 n 1)
    (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p,
    CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u,
      x.2 ≤ (pieceGround74 (main36Ctx point L) L p).card
  stored : ∀ u ∈ L.piece p,
    LocalRuns ord (pieceGround74 (main36Ctx point L) L p)
      (prev p u) (rowS u)
  scratch : PieceScratch74 (main36Ctx point L) L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74
    (pieceGround74 (main36Ctx point L) L p).card

@[expose] public def Q5Entry36 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAt36 point m L i p ord prev rowS

public inductive BaselineEntry36 {n : ℕ} (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory →
      BaselineEntry36 point (setup74Program 128 128) σ
  | keys {σ : Store (wordWidth 96 n)} :
      KeysEntry36 point σ.memory →
      BaselineEntry36 point (geomKeys74 128) σ
  | produce {σ : Store (wordWidth 96 n)} :
      ProduceEntry36 point σ.memory →
      BaselineEntry36 point produce74 σ
  | sm {σ : Store (wordWidth 96 n)} :
      SmEntry36 point σ.memory →
      BaselineEntry36 point smPiece σ
  | pairs {σ : Store (wordWidth 96 n)} :
      AllPairsEntry36 point σ.memory →
      BaselineEntry36 point (allPairs74 bfs74) σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry36 point σ.memory →
      BaselineEntry36 point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry36 point σ.memory →
      BaselineEntry36 point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry36 point σ.memory →
      BaselineEntry36 point q5TypedPiece74 σ

public theorem baselineEntry36_mem {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry36 point st σ) : st ∈ baseUnits35 := by
  cases h <;> simp [baseUnits35]

public theorem baselineEntry36_closed {n : ℕ}
    (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits35 (BaselineEntry36 point) := by
  intro st σ h
  cases h <;> simp [baseUnits35]

public theorem main36Ctx_policy_check {n : ℕ}
    (point : Spec.Input n) (L : StaticData74 n) :
    (main36Ctx point L).Δ = p36Delta n ∧
    (main36Ctx point L).point =
      (fun i ↦ halfCoordinates (point i)) :=
  ⟨rfl, rfl⟩

private theorem ne_of_fp36 {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp36_setup :
    (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp36_keys :
    (geomKeys74 128).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp36_produce :
    produce74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 193)] := by
  decide +kernel
private theorem fp36_sm : smPiece.fingerprint = [(1, 7, 180), (2, 0, 7), (1, 7, 160)] := by
  decide +kernel
private theorem fp36_pairs :
    (allPairs74 bfs74).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 176)] := by
  decide +kernel
private theorem fp36_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp36_row :
    (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp36_q5 :
    q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel
private theorem fp36_geom : main74Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp36_geom35 :
    main35Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp36_prefix :
    main36Prefix.fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel

local macro "np36_fp_absurd" : tactic => `(tactic|
  exact absurd ‹_ = _› (ne_of_fp36 (by
    simp only [fp36_setup, fp36_keys, fp36_produce, fp36_sm, fp36_pairs, fp36_bfs, fp36_row,
      fp36_q5, fp36_geom, fp36_geom35, fp36_prefix]
    decide)))

local macro "np36_inv" : tactic => `(tactic| (cases ‹BaselineEntry36 _ _ _› <;>
  first | assumption | np36_fp_absurd))

section inversion

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry36.setup_inv (h : BaselineEntry36 point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  np36_inv

public theorem BaselineEntry36.keys_inv (h : BaselineEntry36 point (geomKeys74 128) σ) :
    KeysEntry36 point σ.memory := by
  generalize hu : geomKeys74 128 = u at h
  np36_inv

public theorem BaselineEntry36.produce_inv (h : BaselineEntry36 point produce74 σ) :
    ProduceEntry36 point σ.memory := by
  generalize hu : produce74 = u at h
  np36_inv

public theorem BaselineEntry36.sm_inv (h : BaselineEntry36 point smPiece σ) :
    SmEntry36 point σ.memory := by
  generalize hu : smPiece = u at h
  np36_inv

public theorem BaselineEntry36.pairs_inv (h : BaselineEntry36 point (allPairs74 bfs74) σ) :
    AllPairsEntry36 point σ.memory := by
  generalize hu : allPairs74 bfs74 = u at h
  np36_inv

public theorem BaselineEntry36.bfs_inv (h : BaselineEntry36 point bfs74 σ) :
    BfsEntry36 point σ.memory := by
  generalize hu : bfs74 = u at h
  np36_inv

public theorem BaselineEntry36.row_inv (h : BaselineEntry36 point (rowReport bfs74 128) σ) :
    RowEntry36 point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  np36_inv

public theorem BaselineEntry36.q5_inv (h : BaselineEntry36 point q5TypedPiece74 σ) :
    Q5Entry36 point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  np36_inv

end inversion

section Produce

variable {n : ℕ} {point : Spec.Input n}

public theorem produceEntry36_connected_spec {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry36 point m) (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main36Ctx point L) L ∧
      BfsReady74 (main36Ctx point L).point m' ∧
      L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n) :=
  produce74_spec36 point h.setup.toSetupDir36 h.input h.ready h.main conn

public theorem produceEntry36_disconnected_returns {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry36 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds (p36t_main_pos h.main) point 0
    (p36Delta n) h.setup.dir h.input h.ready disc tape c σ hσ
  refine ⟨k, ?_, hk⟩
  unfold produce74 produce74Front
  exact Exec.seqReturned (Exec.seqReturned e)

public theorem produceEntry36_disconnected_unique {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry36 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    {tape : BitTape} {c k : ℕ} {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m)
    {out : Outcome (wordWidth 96 n)} (run : Exec tape produce74 σ c k out) :
    out = .returned (UDG.Spec.exactDiameter point) ∧ k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k₀, e, hk⟩ := produceEntry36_disconnected_returns h disc tape c σ hσ
  obtain ⟨rfl, rfl⟩ := e.deterministic run
  exact ⟨rfl, hk⟩

public theorem produceEntry36_run {σ : Store (wordWidth 96 n)}
    (h : ProduceEntry36 point σ.memory) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main36Ctx point L) L ∧
        BfsReady74 (main36Ctx point L).point σ'.memory ∧
        L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)) := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · obtain ⟨k, σ', run, L, st, rd, hB, fr, hk⟩ :=
      produceEntry36_connected_spec h conn tape c σ rfl
    exact .inr ⟨conn, k, σ', L, run, st, rd, hB, fr, hk⟩
  · exact .inl ⟨conn, produceEntry36_disconnected_returns h conn tape c σ rfl⟩

public theorem produceEntry36_postOn {m : Mem (wordWidth 96 n)} (h : ProduceEntry36 point m) :
    PostOn produce74 m fun m' ↦ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ L : StaticData74 n, Static74 m' (main36Ctx point L) L ∧
        BfsReady74 (main36Ctx point L).point m' ∧
        L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) m m' := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · exact (PostOn.of_memSpec (produceEntry36_connected_spec h conn)).mono
      fun m' ⟨_, L, st, rd, hB, fr, _⟩ ↦ ⟨conn, L, st, rd, hB, fr⟩
  · intro tape c σ k σ' c' hm run
    obtain ⟨e, -⟩ := produceEntry36_disconnected_unique h conn hm run
    cases e

public theorem produceEntry36_of_hyps {m : Mem (wordWidth 96 n)} (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p36Delta n) = 0) : ProduceEntry36 point m :=
  ⟨setup, input, ready, main⟩

end Produce

section adequacy

variable {n : ℕ} {point : Spec.Input n}

public theorem keysEntry36_spec {m : Mem (wordWidth 96 n)} (h : KeysEntry36 point m) :
    MemSpec (geomKeys74 128) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m' ∧ k ≤ 145 * (n + 1) :=
  geomKeys74_spec_word (C := 128) (by norm_num) h.setup.dir h.input

public theorem keysEntry36_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    KeysEntry36 point m :=
  ⟨hn, setup, input⟩

public theorem smEntryAt36_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} {a : ℕ} (h : SmEntryAt36 point m L p a) :
    MemSpec smPiece m fun c m' ↦
      Holds m' 208 (max a (L.pieceEccMax (main36Ctx point L).graph p)) ∧
      FrameOn (fun x ↦ smWp n x ∨ x = 208) m m' ∧ c ≤ smPieceCost (main36Ctx point L) L p :=
  smPiece_spec h.st p h.c180 h.c177 h.c178 h.c179 h.c208 h.fits

public theorem smEntryAt36_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    (p : Fin L.count) {a : ℕ} (st : Static74 m (main36Ctx point L) L)
    (small : Small35 L (p36Delta n) p) (c180 : Holds m 180 p)
    (c177 : Holds m 177 (segBase n 27)) (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) (c208 : Holds m 208 a)
    (fits : a < 2 ^ wordWidth 96 n) : SmEntryAt36 point m L p a :=
  ⟨st, small, c180, c177, c178, c179, c208, fits⟩

public theorem allPairsEntry36_returns {m : Mem (wordWidth 96 n)} (h : AllPairsEntry36 point m)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairs74_exactDiameter bfs74_seeds point 0 (p36Delta n) h.setup.dir h.input h.ready tape c σ hσ

public theorem allPairsEntry36_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir36X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (early : smallFlag74 n (p36Delta n) ≠ 0) : AllPairsEntry36 point m :=
  ⟨hn, setup, input, ready, early⟩

public theorem bfsEntryAt36_spec {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAt36 point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p36Delta n) :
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

public theorem bfsEntryAt36_spec_main36Ctx {m : Mem (wordWidth 96 n)}
    {mask : Fin n → ℕ} {k : ℕ} (h : BfsEntryAt36 point m mask k) (L : StaticData74 n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main36Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n :=
  bfsEntryAt36_spec h (main36Ctx point L) (main36Ctx_policy_check point L).2
    (main36Ctx_policy_check point L).1

public theorem bfsEntryAt36_of_hyps (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p36Delta n)
    {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ} {k : ℕ}
    (hk : k < 2 ^ wordWidth 96 n) (markLe : ∀ u, mask u ≤ 2) (dir : Dir74 m n ctx.Δ)
    (inp : InputAt m (regionBase n .input) ctx.point) (ready : BfsReady74 ctx.point m)
    (depth : Holds m (bfsDepth74 n) k) (marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)) :
    BfsEntryAt36 point m mask k := by
  rw [hpt] at inp ready
  rw [hΔ] at dir
  exact ⟨hk, markLe, dir, inp, ready, depth, marks⟩

public theorem rowEntryAt36_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} (h : RowEntryAt36 point m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow (main36Ctx point L) nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 (main36Ctx point L).point m' ∧ Static74 m' (main36Ctx point L) L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAt36_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m (main36Ctx point L) L) (ready : BfsReady74 (main36Ctx point L).point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAt36 point m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

public theorem q5EntryAt36_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAt36 point m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) (main36Ctx point L) L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' (main36Ctx point L) L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  BeyondImp035Step5.grow74Step5TypedAny_spec rep Cpos C1pos lin T cU (main36Ctx point L) L i p
    ord prev rowS m h.npos h.hi h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

public theorem q5EntryAt36_of_hyps {L : StaticData74 n} (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hi : i < (main36Ctx point L).σ)
    (hp : p ∈ BeyondImp035Partition.selected35 (main36Ctx point L) L)
    (st : Static74 m (main36Ctx point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
      ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (main36Ctx point L) L p).card)
    (stored : ∀ u ∈ L.piece p,
      LocalRuns ord (pieceGround74 (main36Ctx point L) L p) (prev p u) (rowS u))
    (scratch : PieceScratch74 (main36Ctx point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (main36Ctx point L) L p).card) :
    Q5EntryAt36 point m L i p ord prev rowS :=
  ⟨npos, hi, hp, st, src, canon, stored, scratch, c178, c182, c175⟩

end adequacy

section catalogue

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry36.setup_spec
    (h : BaselineEntry36 point (setup74Program 128 128) σ) :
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

public theorem BaselineEntry36.keys_spec (h : BaselineEntry36 point (geomKeys74 128) σ) :
    MemSpec (geomKeys74 128) σ.memory fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n σ.memory m' ∧ k ≤ 145 * (n + 1) :=
  keysEntry36_spec h.keys_inv

public theorem BaselineEntry36.produce_run (h : BaselineEntry36 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main36Ctx point L) L ∧
        BfsReady74 (main36Ctx point L).point σ'.memory ∧
        L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)) :=
  produceEntry36_run h.produce_inv tape c

public theorem BaselineEntry36.sm_spec (h : BaselineEntry36 point smPiece σ) :
    ∃ (L : StaticData74 n) (p : Fin L.count) (a : ℕ),
      MemSpec smPiece σ.memory fun c m' ↦
        Holds m' 208 (max a (L.pieceEccMax (main36Ctx point L).graph p)) ∧
        FrameOn (fun x ↦ smWp n x ∨ x = 208) σ.memory m' ∧
        c ≤ smPieceCost (main36Ctx point L) L p := by
  obtain ⟨L, p, a, e⟩ := h.sm_inv
  exact ⟨L, p, a, smEntryAt36_spec e⟩

public theorem BaselineEntry36.pairs_returns (h : BaselineEntry36 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairsEntry36_returns h.pairs_inv tape c σ rfl

public theorem BaselineEntry36.bfs_spec (h : BaselineEntry36 point bfs74 σ) (L : StaticData74 n) :
    ∃ (mask : Fin n → ℕ) (k : ℕ), MemSpec bfs74 σ.memory fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main36Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) σ.memory m' ∧
      Same low74Query cstackBase σ.memory m' ∧
      Same (seg n) (bfsDist74 n) σ.memory m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) σ.memory m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact ⟨mask, k, bfsEntryAt36_spec_main36Ctx e L⟩

public theorem BaselineEntry36.row_spec (h : BaselineEntry36 point (rowReport bfs74 128) σ) :
    ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
      MemSpec (rowReport bfs74 128) σ.memory fun k' m' ↦
        PositionWords P ((List.finRange n).map fun u ↦
          (reportedRow (main36Ctx point L) nbr lo hi k c u).toNat) m' ∧
        Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
        BfsReady74 (main36Ctx point L).point m' ∧ Static74 m' (main36Ctx point L) L ∧
        FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
          (256 ≤ i ∧ i < seg n) ∨
          (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
          σ.memory m' ∧
        k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  exact ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt36_spec e⟩

public theorem BaselineEntry36.q5_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    (h : BaselineEntry36 point q5TypedPiece74 σ) :
    ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
      (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
      MemSpec q5TypedPiece74 σ.memory fun k m' ↦ ∃ q : Q5Run74 n,
        q.Ok (queryConsts74 T C C1 ε n cU) (main36Ctx point L) L prev ord (i + 1) p
          (∑ u ∈ L.piece p, (rowS u).length) ∧
        RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
        Static74 m' (main36Ctx point L) L ∧
        FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
          (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
          (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
          (regionBase n .query ≤ a ∧ a < segBase n 27)) σ.memory m' ∧
        k ≤ q.cost + q5TypedGlue74 := by
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact ⟨L, i, p, ord, prev, rowS, q5EntryAt36_spec rep Cpos C1pos lin T cU e⟩

end catalogue

public theorem dict36 {n : ℕ} {point : Spec.Input n}
    {m : Mem (wordWidth 96 n)}
    (h : KeysEntry36 point m)
    (ok : geomSpanOk74 (fun i ↦ halfCoordinates (point i)))
    (keys : ∀ v : Fin n,
      Holds m (bfsPrivate74 n + bp74Spare n + v)
        (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) :
    SafeAtG (BaselineEntry36 point) (geomDictProg74 128) m :=
  SafeAtG.of_realFree_memSpec (by decide +kernel)
    (geomDictProg74_spec (C := 128) h.pos (by norm_num)
      h.setup.dir ok keys)

public theorem main36Prefix_units :
    main36Prefix = .seq (setup74Program 128 128) (.seq (pr31Patch 128)
      (.seq (setup31Extra 128) (.seq (pr36Patch 128) (iteCell dir74N main74Zero
        (.seq (geomKeys74 128) (iteCell dir74Disc
          (.seq (geomDictProg74 128) (iteCell dir74Small
            (.seq produce74 (.seq (copyWordCell dir74E dir74Ans)
              (.seq (.seq small74Setup (whileCell 176
                (.seq smTest35 (.seq (iteCell 187 skipStmt smPiece)
                  (.seq (addConstCell 180 180 1) (subConstCell 176 176 1))))))
                sampler74Prologue)))
            (allPairs74 bfs74)))
          .retInf)))))) := rfl

private theorem main74Geom_ne_keys36 : main74Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main74Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main35Geom_ne_keys36 : main35Geom ≠ geomKeys74 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main35Geom, Stmt.seq.sizeOf_spec] at this
  omega

private theorem main36Prefix_ne_setup : main36Prefix ≠ setup74Program 128 128 := by
  intro h
  have := congrArg sizeOf h
  simp only [main36Prefix, Stmt.seq.sizeOf_spec] at this
  omega

public theorem baselineEntry36_not_main74Geom {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} : ¬ BaselineEntry36 point main74Geom σ := by
  intro h
  generalize hu : main74Geom = u at h
  cases h
  case keys => exact main74Geom_ne_keys36 hu
  all_goals np36_fp_absurd

public theorem baselineEntry36_not_main35Geom {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} : ¬ BaselineEntry36 point main35Geom σ := by
  intro h
  generalize hu : main35Geom = u at h
  cases h
  case keys => exact main35Geom_ne_keys36 hu
  all_goals np36_fp_absurd

public theorem baselineEntry36_not_main36Prefix {n : ℕ} {point : Spec.Input n}
    {σ : Store (wordWidth 96 n)} : ¬ BaselineEntry36 point main36Prefix σ := by
  intro h
  generalize hu : main36Prefix = u at h
  cases h
  case setup => exact main36Prefix_ne_setup hu
  all_goals np36_fp_absurd

public theorem main36Prefix_not_mem : main36Prefix ∉ baseUnits35 := by
  intro h
  simp only [baseUnits35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals first | exact main36Prefix_ne_setup h | np36_fp_absurd

public theorem dir74_delta_eq {n a b : ℕ} {m : Mem (wordWidth 96 n)} (ha : Dir74 m n a)
    (hb : Dir74 m n b) (fa : a < 2 ^ wordWidth 96 n) (fb : b < 2 ^ wordWidth 96 n) : a = b := by
  have x := ha.2.2.2.1
  have y := hb.2.2.2.1
  rw [x] at y
  have e := congrArg BitVec.toNat (Value.word.inj (Option.some.inj y))
  simp only [BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt fa, Nat.mod_eq_of_lt fb] at e
  exact e

public theorem dir74_35_not_36_of_ne {n : ℕ} {m : Mem (wordWidth 96 n)}
    (hne : p35Delta n ≠ p36Delta n) : ¬ (Dir74 m n (p35Delta n) ∧ Dir74 m n (p36Delta n)) :=
  fun ⟨a, b⟩ ↦ hne (dir74_delta_eq a b (p35Delta_lt_word n) (p36Delta_lt_word n))

public theorem setupDir35_not_setupDir36_of_ne {n : ℕ} {m : Mem (wordWidth 96 n)}
    (hne : p35Delta n ≠ p36Delta n) : ¬ (SetupDir35 m n ∧ SetupDir36 m n) :=
  fun ⟨a, b⟩ ↦ dir74_35_not_36_of_ne hne ⟨a.dir, b.dir⟩

public theorem static74_35_not_36_of_ne {n : ℕ} {point : Spec.Input n} {m : Mem (wordWidth 96 n)}
    {L L' : StaticData74 n} (hne : p35Delta n ≠ p36Delta n) :
    ¬ (Static74 m (main35Ctx point L) L ∧ Static74 m (main36Ctx point L') L') :=
  fun ⟨a, b⟩ ↦ dir74_35_not_36_of_ne hne ⟨a.dirs.dir, b.dirs.dir⟩

public theorem baselineEntry35_not_baselineEntry36_of_ne {n : ℕ} {point : Spec.Input n}
    {st : Stmt} {σ : Store (wordWidth 96 n)} (hne : p35Delta n ≠ p36Delta n)
    (hst : st ≠ setup74Program 128 128) (h35 : BaselineEntry35 point st σ) :
    ¬ BaselineEntry36 point st σ := by
  intro h36
  cases h35 with
  | setup _ => exact hst rfl
  | keys e => exact dir74_35_not_36_of_ne hne ⟨e.setup.dir, h36.keys_inv.setup.dir⟩
  | produce e => exact dir74_35_not_36_of_ne hne ⟨e.setup.dir, h36.produce_inv.setup.dir⟩
  | sm e =>
    obtain ⟨L, p, a, e⟩ := e
    obtain ⟨L', p', a', e'⟩ := h36.sm_inv
    exact static74_35_not_36_of_ne hne ⟨e.st, e'.st⟩
  | pairs e => exact dir74_35_not_36_of_ne hne ⟨e.setup.dir, h36.pairs_inv.setup.dir⟩
  | bfs e =>
    obtain ⟨mask, k, e⟩ := e
    obtain ⟨mask', k', e'⟩ := h36.bfs_inv
    exact dir74_35_not_36_of_ne hne ⟨e.dir, e'.dir⟩
  | row e =>
    obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := e
    obtain ⟨L', c', P', r', k', lo', hi', nbr', e'⟩ := h36.row_inv
    exact static74_35_not_36_of_ne hne ⟨e.st, e'.st⟩
  | q5 e =>
    obtain ⟨L, i, p, ord, prev, rowS, e⟩ := e
    obtain ⟨L', i', p', ord', prev', rowS', e'⟩ := h36.q5_inv
    exact static74_35_not_36_of_ne hne ⟨e.st, e'.st⟩

public theorem setupDir35X_not_setupDir36X_1025 {m : Mem (wordWidth 96 1025)} :
    ¬ (SetupDir35X m 1025 ∧ SetupDir36X m 1025) :=
  fun h ↦ setupDir35_not_setupDir36_1025 ⟨h.1.toSetupDir35, h.2.toSetupDir36⟩

public theorem not_entry36_of_setupDir35_1025 {point : Spec.Input 1025}
    {m : Mem (wordWidth 96 1025)} (h35 : SetupDir35 m 1025) :
    ¬ KeysEntry36 point m ∧ ¬ ProduceEntry36 point m ∧ ¬ AllPairsEntry36 point m :=
  ⟨fun h ↦ setupDir35_not_setupDir36_1025 ⟨h35, h.setup.toSetupDir36⟩,
    fun h ↦ setupDir35_not_setupDir36_1025 ⟨h35, h.setup.toSetupDir36⟩,
    fun h ↦ setupDir35_not_setupDir36_1025 ⟨h35, h.setup.toSetupDir36⟩⟩

public theorem baselineEntry35_not_baselineEntry36_1025 {point : Spec.Input 1025} {st : Stmt}
    {σ : Store (wordWidth 96 1025)} (hst : st ≠ setup74Program 128 128)
    (h35 : BaselineEntry35 point st σ) : ¬ BaselineEntry36 point st σ :=
  baselineEntry35_not_baselineEntry36_of_ne p35Delta_ne_p36Delta_1025 hst h35

public theorem p35Delta_ne_p36Delta_two_pow_120 : p35Delta (2 ^ 120) ≠ p36Delta (2 ^ 120) := by
  rw [p35Delta_two_pow_120, p36Delta_two_pow_120]; decide

public theorem not_allPairsEntry36_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {m : Mem (wordWidth 96 (2 ^ 120))} : ¬ AllPairsEntry36 point m :=
  fun h ↦ h.early flag_mismatch_two_pow_120.1

public theorem not_produceEntry35_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {m : Mem (wordWidth 96 (2 ^ 120))} : ¬ ProduceEntry35 point m := by
  intro h
  have := h.main
  rw [flag_mismatch_two_pow_120.2] at this
  exact one_ne_zero this

public theorem baselineEntry36_not_pairs_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {σ : Store (wordWidth 96 (2 ^ 120))} : ¬ BaselineEntry36 point (allPairs74 bfs74) σ :=
  fun h ↦ not_allPairsEntry36_two_pow_120 h.pairs_inv

public theorem baselineEntry35_not_produce_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {σ : Store (wordWidth 96 (2 ^ 120))} : ¬ BaselineEntry35 point produce74 σ :=
  fun h ↦ not_produceEntry35_two_pow_120 h.produce_inv

public theorem policy_mismatch_two_pow_120 {point : Spec.Input (2 ^ 120)}
    {m : Mem (wordWidth 96 (2 ^ 120))} :
    (AllPairsEntry35 point m → ¬ AllPairsEntry36 point m) ∧
    ¬ ProduceEntry35 point m ∧
    (SmEntry35 point m → ¬ SmEntry36 point m) ∧
    (∀ {st : Stmt} {σ : Store (wordWidth 96 (2 ^ 120))}, st ≠ setup74Program 128 128 →
      BaselineEntry35 point st σ → ¬ BaselineEntry36 point st σ) := by
  refine ⟨fun _ ↦ not_allPairsEntry36_two_pow_120, not_produceEntry35_two_pow_120, ?_,
    fun hst h35 ↦ baselineEntry35_not_baselineEntry36_of_ne p35Delta_ne_p36Delta_two_pow_120
      hst h35⟩
  rintro ⟨L, p, a, e⟩ ⟨L', p', a', e'⟩
  exact static74_35_not_36_of_ne p35Delta_ne_p36Delta_two_pow_120 ⟨e.st, e'.st⟩

#print axioms baselineEntry36_mem
#print axioms baselineEntry36_closed
#print axioms main36Ctx_policy_check
#print axioms BaselineEntry36.setup_inv
#print axioms BaselineEntry36.keys_inv
#print axioms BaselineEntry36.produce_inv
#print axioms BaselineEntry36.sm_inv
#print axioms BaselineEntry36.pairs_inv
#print axioms BaselineEntry36.bfs_inv
#print axioms BaselineEntry36.row_inv
#print axioms BaselineEntry36.q5_inv
#print axioms produceEntry36_connected_spec
#print axioms produceEntry36_disconnected_returns
#print axioms produceEntry36_disconnected_unique
#print axioms produceEntry36_run
#print axioms produceEntry36_postOn
#print axioms produceEntry36_of_hyps
#print axioms keysEntry36_spec
#print axioms keysEntry36_of_hyps
#print axioms smEntryAt36_spec
#print axioms smEntryAt36_of_hyps
#print axioms allPairsEntry36_returns
#print axioms allPairsEntry36_of_hyps
#print axioms bfsEntryAt36_spec
#print axioms bfsEntryAt36_spec_main36Ctx
#print axioms bfsEntryAt36_of_hyps
#print axioms rowEntryAt36_spec
#print axioms rowEntryAt36_of_hyps
#print axioms q5EntryAt36_spec
#print axioms q5EntryAt36_of_hyps
#print axioms BaselineEntry36.setup_spec
#print axioms BaselineEntry36.keys_spec
#print axioms BaselineEntry36.produce_run
#print axioms BaselineEntry36.sm_spec
#print axioms BaselineEntry36.pairs_returns
#print axioms BaselineEntry36.bfs_spec
#print axioms BaselineEntry36.row_spec
#print axioms BaselineEntry36.q5_spec
#print axioms dict36
#print axioms main36Prefix_units
#print axioms baselineEntry36_not_main74Geom
#print axioms baselineEntry36_not_main35Geom
#print axioms baselineEntry36_not_main36Prefix
#print axioms main36Prefix_not_mem
#print axioms dir74_delta_eq
#print axioms dir74_35_not_36_of_ne
#print axioms setupDir35_not_setupDir36_of_ne
#print axioms static74_35_not_36_of_ne
#print axioms baselineEntry35_not_baselineEntry36_of_ne
#print axioms setupDir35X_not_setupDir36X_1025
#print axioms not_entry36_of_setupDir35_1025
#print axioms baselineEntry35_not_baselineEntry36_1025
#print axioms p35Delta_ne_p36Delta_two_pow_120
#print axioms not_allPairsEntry36_two_pow_120
#print axioms not_produceEntry35_two_pow_120
#print axioms baselineEntry36_not_pairs_two_pow_120
#print axioms baselineEntry35_not_produce_two_pow_120
#print axioms policy_mismatch_two_pow_120

end UDG.Ram
