module

public import BeyondImp033NPCatalogueAudit
public import BeyondImp034PrefixAudit

namespace UDG.Ram

open BaselineAudit ImproveAudit
  BeyondImp034Prefix BeyondImp034Param UDG.Spec

public structure GeomEntry34 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir34X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))

public structure BfsEntryAt34 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n (p34Delta n)
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74
    (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n,
    Holds m (bfsSeed74 n + u) (mask u)

@[expose] public def BfsEntry34 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ),
    BfsEntryAt34 point m mask k

public structure RowEntryAt34 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool) : Prop where
  st : Static74 m (main34Ctx point L) L
  ready : BfsReady74 (main34Ctx point L).point m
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

@[expose] public def RowEntry34 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAt34 point m L c P r k lo hi nbr

public structure Q5EntryAt34 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count)
    (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < (main34Ctx point L).σ
  hp : p ∈ largePieces74 (main34Ctx point L) L
  st : Static74 m (main34Ctx point L) L
  src : RowList74 m (slotBase74 n 1)
    (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p,
    CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u,
      x.2 ≤ (pieceGround74 (main34Ctx point L) L p).card
  stored : ∀ u ∈ L.piece p,
    LocalRuns ord (pieceGround74 (main34Ctx point L) L p)
      (prev p u) (rowS u)
  scratch : PieceScratch74 (main34Ctx point L) L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74
    (pieceGround74 (main34Ctx point L) L p).card

@[expose] public def Q5Entry34 {n : ℕ}
    (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAt34 point m L i p ord prev rowS

public inductive BaselineEntry34 {n : ℕ}
    (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory →
      BaselineEntry34 point (setup74Program 128 128) σ
  | geom {σ : Store (wordWidth 96 n)} :
      GeomEntry34 point σ.memory →
      BaselineEntry34 point main74Geom σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry34 point σ.memory →
      BaselineEntry34 point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry34 point σ.memory →
      BaselineEntry34 point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry34 point σ.memory →
      BaselineEntry34 point q5TypedPiece74 σ

public theorem baselineEntry34_mem {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry34 point st σ) : st ∈ baseUnits := by
  cases h <;> simp [baseUnits]

public theorem baselineEntry34_closed {n : ℕ} (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits (BaselineEntry34 point) :=
  fun _ _ h ↦ baselineEntry34_mem h

public theorem main34Ctx_policy_check {n : ℕ}
    (point : Spec.Input n) (L : StaticData74 n) :
    (main34Ctx point L).Δ = p34Delta n ∧
    (main34Ctx point L).point =
      (fun i ↦ halfCoordinates (point i)) :=
  ⟨rfl, rfl⟩

private theorem ne_of_fp34 {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp34_setup :
    (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp34_geom : main74Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp34_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp34_row :
    (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp34_q5 : q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel

section inversion

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry34.setup_inv (h : BaselineEntry34 point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  cases h with
  | setup e => exact e
  | geom => exact absurd hu (ne_of_fp34 (by rw [fp34_setup, fp34_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp34 (by rw [fp34_setup, fp34_bfs]; decide))
  | row => exact absurd hu (ne_of_fp34 (by rw [fp34_setup, fp34_row]; decide))
  | q5 => exact absurd hu (ne_of_fp34 (by rw [fp34_setup, fp34_q5]; decide))

public theorem BaselineEntry34.geom_inv (h : BaselineEntry34 point main74Geom σ) :
    GeomEntry34 point σ.memory := by
  generalize hu : main74Geom = u at h
  cases h with
  | geom e => exact e
  | setup => exact absurd hu (ne_of_fp34 (by rw [fp34_geom, fp34_setup]; decide))
  | bfs => exact absurd hu (ne_of_fp34 (by rw [fp34_geom, fp34_bfs]; decide))
  | row => exact absurd hu (ne_of_fp34 (by rw [fp34_geom, fp34_row]; decide))
  | q5 => exact absurd hu (ne_of_fp34 (by rw [fp34_geom, fp34_q5]; decide))

public theorem BaselineEntry34.bfs_inv (h : BaselineEntry34 point bfs74 σ) :
    BfsEntry34 point σ.memory := by
  generalize hu : bfs74 = u at h
  cases h with
  | bfs e => exact e
  | setup => exact absurd hu (ne_of_fp34 (by rw [fp34_bfs, fp34_setup]; decide))
  | geom => exact absurd hu (ne_of_fp34 (by rw [fp34_bfs, fp34_geom]; decide))
  | row => exact absurd hu (ne_of_fp34 (by rw [fp34_bfs, fp34_row]; decide))
  | q5 => exact absurd hu (ne_of_fp34 (by rw [fp34_bfs, fp34_q5]; decide))

public theorem BaselineEntry34.row_inv (h : BaselineEntry34 point (rowReport bfs74 128) σ) :
    RowEntry34 point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  cases h with
  | row e => exact e
  | setup => exact absurd hu (ne_of_fp34 (by rw [fp34_row, fp34_setup]; decide))
  | geom => exact absurd hu (ne_of_fp34 (by rw [fp34_row, fp34_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp34 (by rw [fp34_row, fp34_bfs]; decide))
  | q5 => exact absurd hu (ne_of_fp34 (by rw [fp34_row, fp34_q5]; decide))

public theorem BaselineEntry34.q5_inv (h : BaselineEntry34 point q5TypedPiece74 σ) :
    Q5Entry34 point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  cases h with
  | q5 e => exact e
  | setup => exact absurd hu (ne_of_fp34 (by rw [fp34_q5, fp34_setup]; decide))
  | geom => exact absurd hu (ne_of_fp34 (by rw [fp34_q5, fp34_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp34 (by rw [fp34_q5, fp34_bfs]; decide))
  | row => exact absurd hu (ne_of_fp34 (by rw [fp34_q5, fp34_row]; decide))

end inversion

section adequacy

variable {n : ℕ} {point : Spec.Input n}

public theorem geomEntry34_run {σ : Store (wordWidth 96 n)}
    (h : GeomEntry34 point σ.memory) (tape : BitTape) (c : ℕ) :
    (Early34 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early34 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main34At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps34 n + pr34SmallSteps n + 24) :=
  main34Geom_run point rfl h.pos h.setup h.input tape c

public theorem geomEntry34_of_hyps {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir34X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    GeomEntry34 point m :=
  ⟨hn, setup, input⟩

public theorem bfsEntryAt34_spec {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAt34 point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p34Delta n) :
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

public theorem bfsEntryAt34_spec_main34Ctx {m : Mem (wordWidth 96 n)}
    {mask : Fin n → ℕ} {k : ℕ} (h : BfsEntryAt34 point m mask k) (L : StaticData74 n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main34Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n :=
  bfsEntryAt34_spec h (main34Ctx point L) (main34Ctx_policy_check point L).2
    (main34Ctx_policy_check point L).1

public theorem bfsEntryAt34_of_hyps (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = p34Delta n)
    {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ} {k : ℕ}
    (hk : k < 2 ^ wordWidth 96 n) (markLe : ∀ u, mask u ≤ 2) (dir : Dir74 m n ctx.Δ)
    (inp : InputAt m (regionBase n .input) ctx.point) (ready : BfsReady74 ctx.point m)
    (depth : Holds m (bfsDepth74 n) k) (marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)) :
    BfsEntryAt34 point m mask k := by
  rw [hpt] at inp ready
  rw [hΔ] at dir
  exact ⟨hk, markLe, dir, inp, ready, depth, marks⟩

public theorem rowEntryAt34_spec {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} (h : RowEntryAt34 point m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow (main34Ctx point L) nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 (main34Ctx point L).point m' ∧ Static74 m' (main34Ctx point L) L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAt34_of_hyps {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m (main34Ctx point L) L) (ready : BfsReady74 (main34Ctx point L).point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAt34 point m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

public theorem q5EntryAt34_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAt34 point m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) (main34Ctx point L) L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' (main34Ctx point L) L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  grow74Step5Typed_spec rep Cpos C1pos lin T cU (main34Ctx point L) L i p ord prev rowS m h.npos
    h.hi h.hp h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

public theorem q5EntryAt34_of_hyps {L : StaticData74 n} (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hi : i < (main34Ctx point L).σ)
    (hp : p ∈ largePieces74 (main34Ctx point L) L)
    (st : Static74 m (main34Ctx point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
      ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (main34Ctx point L) L p).card)
    (stored : ∀ u ∈ L.piece p,
      LocalRuns ord (pieceGround74 (main34Ctx point L) L p) (prev p u) (rowS u))
    (scratch : PieceScratch74 (main34Ctx point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (main34Ctx point L) L p).card) :
    Q5EntryAt34 point m L i p ord prev rowS :=
  ⟨npos, hi, hp, st, src, canon, stored, scratch, c178, c182, c175⟩

end adequacy

section catalogue

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry34.setup_spec
    (h : BaselineEntry34 point (setup74Program 128 128) σ) :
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

public theorem BaselineEntry34.geom_run (h : BaselineEntry34 point main74Geom σ)
    (tape : BitTape) (c : ℕ) :
    (Early34 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early34 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main34At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps34 n + pr34SmallSteps n + 24) :=
  geomEntry34_run h.geom_inv tape c

public theorem BaselineEntry34.bfs_spec (h : BaselineEntry34 point bfs74 σ) (L : StaticData74 n) :
    ∃ (mask : Fin n → ℕ) (k : ℕ), MemSpec bfs74 σ.memory fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (main34Ctx point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) σ.memory m' ∧
      Same low74Query cstackBase σ.memory m' ∧
      Same (seg n) (bfsDist74 n) σ.memory m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) σ.memory m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact ⟨mask, k, bfsEntryAt34_spec_main34Ctx e L⟩

public theorem BaselineEntry34.row_spec (h : BaselineEntry34 point (rowReport bfs74 128) σ) :
    ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
      MemSpec (rowReport bfs74 128) σ.memory fun k' m' ↦
        PositionWords P ((List.finRange n).map fun u ↦
          (reportedRow (main34Ctx point L) nbr lo hi k c u).toNat) m' ∧
        Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
        BfsReady74 (main34Ctx point L).point m' ∧ Static74 m' (main34Ctx point L) L ∧
        FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
          (256 ≤ i ∧ i < seg n) ∨
          (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
          σ.memory m' ∧
        k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  exact ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt34_spec e⟩

public theorem BaselineEntry34.q5_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    (h : BaselineEntry34 point q5TypedPiece74 σ) :
    ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
      (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
      MemSpec q5TypedPiece74 σ.memory fun k m' ↦ ∃ q : Q5Run74 n,
        q.Ok (queryConsts74 T C C1 ε n cU) (main34Ctx point L) L prev ord (i + 1) p
          (∑ u ∈ L.piece p, (rowS u).length) ∧
        RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
        Static74 m' (main34Ctx point L) L ∧
        FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
          (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
          (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
          (regionBase n .query ≤ a ∧ a < segBase n 27)) σ.memory m' ∧
        k ≤ q.cost + q5TypedGlue74 := by
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact ⟨L, i, p, ord, prev, rowS, q5EntryAt34_spec rep Cpos C1pos lin T cU e⟩

end catalogue

public theorem p33Delta_16385 : BeyondImp033Param.p33Delta 16385 = 2 :=
  BeyondImp033Param.p33Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e <;> norm_num⟩

public theorem p34Delta_16385 : p34Delta 16385 = 3 :=
  p34Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e <;> norm_num⟩

public theorem setupDir33_not_setupDir34_16385 {m : Mem (wordWidth 96 16385)} :
    ¬ (BeyondImp033Param.SetupDir33 m 16385 ∧ SetupDir34 m 16385) := by
  rintro ⟨h33, h34⟩
  have a := h33.dir.2.2.2.1
  have b := h34.dir.2.2.2.1
  rw [p33Delta_16385] at a
  rw [p34Delta_16385, a] at b
  have e := congrArg BitVec.toNat (Value.word.inj (Option.some.inj b))
  have hp : (2 + 2) ^ 2 ≤ 2 ^ wordWidth 96 16385 := by
    have := sq_le_two_pow_wordWidth (K := 96) (N := 16385) (by norm_num)
    exact le_trans (by norm_num) this
  simp only [BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

public theorem setupDir33X_not_setupDir34X_16385 {m : Mem (wordWidth 96 16385)} :
    ¬ (BeyondImp033Prefix.SetupDir33X m 16385 ∧ SetupDir34X m 16385) :=
  fun h ↦ setupDir33_not_setupDir34_16385 ⟨h.1.toSetupDir33, h.2.toSetupDir34⟩

#print axioms baselineEntry34_mem
#print axioms baselineEntry34_closed
#print axioms main34Ctx_policy_check
#print axioms BaselineEntry34.setup_inv
#print axioms BaselineEntry34.geom_inv
#print axioms BaselineEntry34.bfs_inv
#print axioms BaselineEntry34.row_inv
#print axioms BaselineEntry34.q5_inv
#print axioms geomEntry34_run
#print axioms geomEntry34_of_hyps
#print axioms bfsEntryAt34_spec
#print axioms bfsEntryAt34_spec_main34Ctx
#print axioms bfsEntryAt34_of_hyps
#print axioms rowEntryAt34_spec
#print axioms rowEntryAt34_of_hyps
#print axioms q5EntryAt34_spec
#print axioms q5EntryAt34_of_hyps
#print axioms BaselineEntry34.setup_spec
#print axioms BaselineEntry34.geom_run
#print axioms BaselineEntry34.bfs_spec
#print axioms BaselineEntry34.row_spec
#print axioms BaselineEntry34.q5_spec
#print axioms p33Delta_16385
#print axioms p34Delta_16385
#print axioms setupDir33_not_setupDir34_16385
#print axioms setupDir33X_not_setupDir34X_16385

end UDG.Ram
