module

public import BeyondImp033NPCriterionAudit
public import Setup74InputAudit
public import Bfs74SeedsAudit
public import View74RowsAudit
public import Round74SpecAudit
public import Grow74Step5TypedPieceAudit
public import BeyondImp033ParamAudit

namespace UDG.Ram

open BaselineAudit ImproveAudit BeyondImp033Prefix BeyondImp033Param UDG.Spec

@[expose] public def baseUnits : List Stmt :=
  [setup74Program 128 128, main74Geom, bfs74, rowReport bfs74 128, q5TypedPiece74]

public theorem NPCtx_point {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (L : StaticData74 n) : (NPCtx v point L).point = fun i ↦ halfCoordinates (point i) := by
  cases v <;> rfl

@[expose] public def SetupEntry {n : ℕ} (point : Spec.Input n) (m : Mem (wordWidth 96 n)) : Prop :=
  InputAt m 0 point

public structure GeomEntry {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : NPSetupDir v m n
  input : InputAt m (regionBase n .input) (fun i ↦ halfCoordinates (point i))

public structure BfsEntryAt {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n (NPDelta v n)
  input : InputAt m (regionBase n .input) (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)

@[expose] public def BfsEntry {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ), BfsEntryAt v point m mask k

public structure RowEntryAt {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool) :
    Prop where
  st : Static74 m (NPCtx v point L) L
  ready : BfsReady74 (NPCtx v point L).point m
  rowsLo : regionBase n .bfsWork + seg n ≤ P
  rowsFit : P + n < 2 ^ wordWidth 96 n
  hk : k < 2 ^ wordWidth 96 n
  loFit : lo < 2 ^ wordWidth 96 n
  hiFit : hi < 2 ^ wordWidth 96 n
  wpCell : Holds m (128 + 1) P
  kCell : Holds m (128 + 2) k
  nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr))
  loCell : Holds m (128 + 4) lo
  hiCell : Holds m (128 + 5) hi
  cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c)
  rcCell : Holds m (128 + 9) r

@[expose] public def RowEntry {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAt v point m L c P r k lo hi nbr

public structure Q5EntryAt {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < (NPCtx v point L).σ
  hp : p ∈ largePieces74 (NPCtx v point L) L
  st : Static74 m (NPCtx v point L) L
  src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (NPCtx v point L) L p).card
  stored : ∀ u ∈ L.piece p, LocalRuns ord (pieceGround74 (NPCtx v point L) L p) (prev p u) (rowS u)
  scratch : PieceScratch74 (NPCtx v point L) L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74 (pieceGround74 (NPCtx v point L) L p).card

@[expose] public def Q5Entry {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAt v point m L i p ord prev rowS

public inductive BaselineEntry {n : ℕ} (v : NPVersion) (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory → BaselineEntry v point (setup74Program 128 128) σ
  | geom {σ : Store (wordWidth 96 n)} :
      GeomEntry v point σ.memory → BaselineEntry v point main74Geom σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry v point σ.memory → BaselineEntry v point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry v point σ.memory → BaselineEntry v point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry v point σ.memory → BaselineEntry v point q5TypedPiece74 σ

public theorem baselineEntry_mem {n : ℕ} {v : NPVersion} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry v point st σ) : st ∈ baseUnits := by
  cases h <;> simp [baseUnits]

public theorem baselineEntry_closed {n : ℕ} (v : NPVersion) (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits (BaselineEntry v point) :=
  fun _ _ h ↦ baselineEntry_mem h

@[expose] public def Stmt.prims : Stmt → List Instruction
  | .prim i => [i]
  | .ret _ | .retInf => []
  | .seq a b => a.prims ++ b.prims
  | .ite _ a b => a.prims ++ b.prims
  | .loop _ b => b.prims

@[expose] public def Instruction.code : Instruction → ℕ × ℕ × ℕ
  | .wordConst d x => (1, d, x)
  | .load _ d a => (2, d, a)
  | .store a s => (3, a, s)
  | .wordBinary _ d l r => (4, d, 1000 * l + r)
  | _ => (0, 0, 0)

@[expose] public def Stmt.fingerprint (st : Stmt) : List (ℕ × ℕ × ℕ) :=
  (st.prims.take 3).map Instruction.code

private theorem ne_of_fp {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp_setup : (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp_geom : main74Geom.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp_row : (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp_q5 : q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel

section inversion

variable {n : ℕ} {v : NPVersion} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry.setup_inv (h : BaselineEntry v point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  cases h with
  | setup e => exact e
  | geom => exact absurd hu (ne_of_fp (by rw [fp_setup, fp_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp (by rw [fp_setup, fp_bfs]; decide))
  | row => exact absurd hu (ne_of_fp (by rw [fp_setup, fp_row]; decide))
  | q5 => exact absurd hu (ne_of_fp (by rw [fp_setup, fp_q5]; decide))

public theorem BaselineEntry.geom_inv (h : BaselineEntry v point main74Geom σ) :
    GeomEntry v point σ.memory := by
  generalize hu : main74Geom = u at h
  cases h with
  | geom e => exact e
  | setup => exact absurd hu (ne_of_fp (by rw [fp_geom, fp_setup]; decide))
  | bfs => exact absurd hu (ne_of_fp (by rw [fp_geom, fp_bfs]; decide))
  | row => exact absurd hu (ne_of_fp (by rw [fp_geom, fp_row]; decide))
  | q5 => exact absurd hu (ne_of_fp (by rw [fp_geom, fp_q5]; decide))

public theorem BaselineEntry.bfs_inv (h : BaselineEntry v point bfs74 σ) :
    BfsEntry v point σ.memory := by
  generalize hu : bfs74 = u at h
  cases h with
  | bfs e => exact e
  | setup => exact absurd hu (ne_of_fp (by rw [fp_bfs, fp_setup]; decide))
  | geom => exact absurd hu (ne_of_fp (by rw [fp_bfs, fp_geom]; decide))
  | row => exact absurd hu (ne_of_fp (by rw [fp_bfs, fp_row]; decide))
  | q5 => exact absurd hu (ne_of_fp (by rw [fp_bfs, fp_q5]; decide))

public theorem BaselineEntry.row_inv (h : BaselineEntry v point (rowReport bfs74 128) σ) :
    RowEntry v point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  cases h with
  | row e => exact e
  | setup => exact absurd hu (ne_of_fp (by rw [fp_row, fp_setup]; decide))
  | geom => exact absurd hu (ne_of_fp (by rw [fp_row, fp_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp (by rw [fp_row, fp_bfs]; decide))
  | q5 => exact absurd hu (ne_of_fp (by rw [fp_row, fp_q5]; decide))

public theorem BaselineEntry.q5_inv (h : BaselineEntry v point q5TypedPiece74 σ) :
    Q5Entry v point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  cases h with
  | q5 e => exact e
  | setup => exact absurd hu (ne_of_fp (by rw [fp_q5, fp_setup]; decide))
  | geom => exact absurd hu (ne_of_fp (by rw [fp_q5, fp_geom]; decide))
  | bfs => exact absurd hu (ne_of_fp (by rw [fp_q5, fp_bfs]; decide))
  | row => exact absurd hu (ne_of_fp (by rw [fp_q5, fp_row]; decide))

end inversion

section adequacy

variable {n : ℕ} {point : Spec.Input n}

public theorem setupEntry_spec {m : Mem (wordWidth 96 n)} (h : SetupEntry point m) :
    MemSpec (setup74Program 128 128) m fun k m' ↦
      SetupDir74 m' n ∧
      InputAt m' (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧
      Same dir74E dir74Small m m' ∧ Same (dir74Small + 1) 224 m m' ∧ Same 250 cstackBase m m' ∧
      Same (regionBase n .input + 2 * n + 1) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ setup74Steps n :=
  setup74_spec (by norm_num) (by norm_num) h

public theorem setupEntry_of_hyps {m : Mem (wordWidth 96 n)} (input : InputAt m 0 point) :
    SetupEntry point m :=
  input

public theorem geomEntry_run_baseline {σ : Store (wordWidth 96 n)}
    (h : GeomEntry .baseline point σ.memory) (tape : BitTape) (c : ℕ) :
    (Early74 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early74 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main74At point σ0 L ∧ k ≤ geomSteps74 n + produceSteps n + small74Steps n + 24) :=
  main74Geom_run point rfl h.pos h.setup h.input tape c

public theorem geomEntry_run_imp31 {σ : Store (wordWidth 96 n)}
    (h : GeomEntry .imp31 point σ.memory) (tape : BitTape) (c : ℕ) :
    (Early31 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early31 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main31AtX point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps31 n + pr31SmallSteps n + 24) :=
  main31GeomX_run point rfl h.pos h.setup h.input tape c

public theorem geomEntry_run_imp33 {σ : Store (wordWidth 96 n)}
    (h : GeomEntry .imp33 point σ.memory) (tape : BitTape) (c : ℕ) :
    (Early33 point ∧
      ∃ k, Exec tape main74Geom σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ geomSteps74 n + (n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34) +
          (bfsSteps74 bs74CB n + 87 * n + 74) + 6) ∨
    (¬ Early33 point ∧ ∃ k σ0 L, Exec tape main74Geom σ c k (.normal σ0 c) ∧
        Main33At point σ0 L ∧
        k ≤ geomSteps74 n + produceSteps33 n + pr33SmallSteps n + 24) :=
  main33Geom_run point rfl h.pos h.setup h.input tape c

public theorem geomEntry_of_hyps_baseline {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    GeomEntry .baseline point m :=
  ⟨hn, setup, input⟩

public theorem geomEntry_of_hyps_imp31 {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir31X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    GeomEntry .imp31 point m :=
  ⟨hn, setup, input⟩

public theorem geomEntry_of_hyps_imp33 {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (setup : SetupDir33X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    GeomEntry .imp33 point m :=
  ⟨hn, setup, input⟩

public theorem bfsEntryAt_spec {v : NPVersion} {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAt v point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = NPDelta v n) :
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

public theorem bfsEntryAt_spec_npCtx {v : NPVersion} {m : Mem (wordWidth 96 n)}
    {mask : Fin n → ℕ} {k : ℕ} (h : BfsEntryAt v point m mask k) (L : StaticData74 n) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (NPCtx v point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n :=
  bfsEntryAt_spec h (NPCtx v point L) (NPCtx_point v point L) (NPCtx_delta v point L)

public theorem bfsEntryAt_of_hyps {v : NPVersion} (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = NPDelta v n)
    {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ} {k : ℕ}
    (hk : k < 2 ^ wordWidth 96 n) (markLe : ∀ u, mask u ≤ 2) (dir : Dir74 m n ctx.Δ)
    (inp : InputAt m (regionBase n .input) ctx.point) (ready : BfsReady74 ctx.point m)
    (depth : Holds m (bfsDepth74 n) k) (marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)) :
    BfsEntryAt v point m mask k := by
  rw [hpt] at inp ready
  rw [hΔ] at dir
  exact ⟨hk, markLe, dir, inp, ready, depth, marks⟩

public theorem rowEntryAt_spec {v : NPVersion} {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} (h : RowEntryAt v point m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow (NPCtx v point L) nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 (NPCtx v point L).point m' ∧ Static74 m' (NPCtx v point L) L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAt_of_hyps {v : NPVersion} {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m (NPCtx v point L) L) (ready : BfsReady74 (NPCtx v point L).point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAt v point m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

public theorem q5EntryAt_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) {v : NPVersion}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAt v point m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) (NPCtx v point L) L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' (NPCtx v point L) L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  grow74Step5Typed_spec rep Cpos C1pos lin T cU (NPCtx v point L) L i p ord prev rowS m h.npos
    h.hi h.hp h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

public theorem q5EntryAt_of_hyps {v : NPVersion} {L : StaticData74 n} (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hi : i < (NPCtx v point L).σ) (hp : p ∈ largePieces74 (NPCtx v point L) L)
    (st : Static74 m (NPCtx v point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
      ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 (NPCtx v point L) L p).card)
    (stored : ∀ u ∈ L.piece p,
      LocalRuns ord (pieceGround74 (NPCtx v point L) L p) (prev p u) (rowS u))
    (scratch : PieceScratch74 (NPCtx v point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (NPCtx v point L) L p).card) :
    Q5EntryAt v point m L i p ord prev rowS :=
  ⟨npos, hi, hp, st, src, canon, stored, scratch, c178, c182, c175⟩

end adequacy

section catalogue

variable {n : ℕ} {v : NPVersion} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry.setup_spec (h : BaselineEntry v point (setup74Program 128 128) σ) :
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

public theorem BaselineEntry.bfs_spec (h : BaselineEntry v point bfs74 σ) (L : StaticData74 n) :
    ∃ (mask : Fin n → ℕ) (k : ℕ), MemSpec bfs74 σ.memory fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph (NPCtx v point L).graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) σ.memory m' ∧
      Same low74Query cstackBase σ.memory m' ∧
      Same (seg n) (bfsDist74 n) σ.memory m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) σ.memory m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  exact ⟨mask, k, bfsEntryAt_spec_npCtx e L⟩

public theorem BaselineEntry.row_spec (h : BaselineEntry v point (rowReport bfs74 128) σ) :
    ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
      MemSpec (rowReport bfs74 128) σ.memory fun k' m' ↦
        PositionWords P ((List.finRange n).map fun u ↦
          (reportedRow (NPCtx v point L) nbr lo hi k c u).toNat) m' ∧
        Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
        BfsReady74 (NPCtx v point L).point m' ∧ Static74 m' (NPCtx v point L) L ∧
        FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
          (256 ≤ i ∧ i < seg n) ∨
          (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
          σ.memory m' ∧
        k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n := by
  obtain ⟨L, c, P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  exact ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt_spec e⟩

public theorem BaselineEntry.q5_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ)
    (h : BaselineEntry v point q5TypedPiece74 σ) :
    ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
      (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
      MemSpec q5TypedPiece74 σ.memory fun k m' ↦ ∃ q : Q5Run74 n,
        q.Ok (queryConsts74 T C C1 ε n cU) (NPCtx v point L) L prev ord (i + 1) p
          (∑ u ∈ L.piece p, (rowS u).length) ∧
        RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
        Static74 m' (NPCtx v point L) L ∧
        FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
          (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
          (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
          (regionBase n .query ≤ a ∧ a < segBase n 27)) σ.memory m' ∧
        k ≤ q.cost + q5TypedGlue74 := by
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact ⟨L, i, p, ord, prev, rowS, q5EntryAt_spec rep Cpos C1pos lin T cU e⟩

end catalogue

public theorem delta74_two : delta74 2 = 1 := by
  have h1 := delta74_pow_le 2
  have h2 := lt_delta74_succ_pow 2
  rcases Nat.lt_or_ge (delta74 2) 2 with h | h
  · interval_cases hd : delta74 2
    · norm_num at h2
    · rfl
  · have : 2 ^ 18 ≤ delta74 2 ^ 18 := Nat.pow_le_pow_left h 18
    omega

public theorem p33Delta_two : p33Delta 2 = 2 :=
  p33Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e <;> norm_num⟩

public theorem setupDir74_not_setupDir33_two {m : Mem (wordWidth 96 2)} :
    ¬ (SetupDir74 m 2 ∧ SetupDir33 m 2) := by
  rintro ⟨h74, h33⟩
  have a := h74.dir.2.2.2.1
  have b := h33.dir.2.2.2.1
  rw [delta74_two] at a
  rw [p33Delta_two, a] at b
  have e := congrArg BitVec.toNat (Value.word.inj (Option.some.inj b))
  have hp : (2 + 2) ^ 2 ≤ 2 ^ wordWidth 96 2 := sq_le_two_pow_wordWidth (by norm_num)
  simp only [BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

#print axioms NPCtx_point
#print axioms baselineEntry_mem
#print axioms baselineEntry_closed
#print axioms BaselineEntry.setup_inv
#print axioms BaselineEntry.geom_inv
#print axioms BaselineEntry.bfs_inv
#print axioms BaselineEntry.row_inv
#print axioms BaselineEntry.q5_inv
#print axioms setupEntry_spec
#print axioms setupEntry_of_hyps
#print axioms geomEntry_run_baseline
#print axioms geomEntry_run_imp31
#print axioms geomEntry_run_imp33
#print axioms geomEntry_of_hyps_baseline
#print axioms geomEntry_of_hyps_imp31
#print axioms geomEntry_of_hyps_imp33
#print axioms bfsEntryAt_spec
#print axioms bfsEntryAt_spec_npCtx
#print axioms bfsEntryAt_of_hyps
#print axioms rowEntryAt_spec
#print axioms rowEntryAt_of_hyps
#print axioms q5EntryAt_spec
#print axioms q5EntryAt_of_hyps
#print axioms BaselineEntry.setup_spec
#print axioms BaselineEntry.bfs_spec
#print axioms BaselineEntry.row_spec
#print axioms BaselineEntry.q5_spec
#print axioms delta74_two
#print axioms p33Delta_two
#print axioms setupDir74_not_setupDir33_two

end UDG.Ram
