module

public import BeyondImp038StageAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UDG.Ram

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags BeyondImp037Param BeyondImp038Param UDG.Spec

public structure KeysEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir38X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))

public structure ProduceEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  setup : SetupDir38X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  main : smallFlag74 n (p38Delta n) = 0

public structure AllPairsEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop where
  pos : 0 < n
  setup : SetupDir38X m n
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  early : smallFlag74 n (p38Delta n) ≠ 0

public structure InsideEntryAtC {n : ℕ} (ctx : Section74Context n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (p : Fin L.count) : Prop where
  st : Static74 m ctx L
  small : Small35 L ctx.Δ p
  c128 : Holds m 128 p
  c129 : Holds m 129 (segBase n 27 + 9 * (n + 1))

public structure BfsEntryAtD {n : ℕ} (Δ : ℕ) (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) (mask : Fin n → ℕ) (k : ℕ) : Prop where
  depthFits : k < 2 ^ wordWidth 96 n
  maskLe : ∀ u, mask u ≤ 2
  dir : Dir74 m n Δ
  input : InputAt m (regionBase n .input)
    (fun i ↦ halfCoordinates (point i))
  ready : BfsReady74 (fun i ↦ halfCoordinates (point i)) m
  depth : Holds m (bfsDepth74 n) k
  marks : ∀ u : Fin n, Holds m (bfsSeed74 n + u) (mask u)

public structure RowEntryAtC {n : ℕ} (ctx : Section74Context n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool) : Prop where
  st : Static74 m ctx L
  ready : BfsReady74 ctx.point m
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

public structure Q5EntryAtC {n : ℕ} (ctx : Section74Context n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) : Prop where
  npos : 0 < n
  hi : i < ctx.σ
  hp : p ∈ BeyondImp035Partition.selected35 ctx L
  st : Static74 m ctx L
  src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS)
  canon : ∀ u ∈ L.piece p, CanonicalRuns (rowS u) ∧
    ∀ x ∈ rowS u, x.2 ≤ (pieceGround74 ctx L p).card
  stored : ∀ u ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p) (prev p u) (rowS u)
  scratch : PieceScratch74 ctx L p ord m
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item (i + 1)
  c175 : Holds m convRCell74 (pieceGround74 ctx L p).card

section bridges

variable {n : ℕ} {point : Spec.Input n} {m : Mem (wordWidth 96 n)} {L : StaticData74 n}

public theorem insideEntryAt37_iff {p : Fin L.count} :
    InsideEntryAtC (main37Ctx point L) m L p ↔
      BeyondImp037SmallTree.InsideEntryAt37 point m L p :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

public theorem bfsEntryAt37_iff {mask : Fin n → ℕ} {k : ℕ} :
    BfsEntryAtD (p37Delta n) point m mask k ↔ BfsEntryAt37 point m mask k :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

public theorem rowEntryAt37_iff {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool} :
    RowEntryAtC (main37Ctx point L) m L c P r k lo hi nbr ↔
      RowEntryAt37 point m L c P r k lo hi nbr :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
    fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩⟩

public theorem q5EntryAt37_iff {i : ℕ} {p : Fin L.count} {ord : Fin n ≃ Fin n}
    {prev : Fin L.count → Fin n → Set (Fin n)} {rowS : Fin n → List (ℕ × ℕ)} :
    Q5EntryAtC (main37Ctx point L) m L i p ord prev rowS ↔
      Q5EntryAt37 point m L i p ord prev rowS :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩⟩

end bridges

@[expose] public def InsideEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (p : Fin L.count), InsideEntryAtC (main38Ctx point L) m L p

@[expose] public def BfsEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (mask : Fin n → ℕ) (k : ℕ), BfsEntryAtD (p38Delta n) point m mask k

@[expose] public def RowEntry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (c : Fin n) (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAtC (main38Ctx point L) m L c P r k lo hi nbr

@[expose] public def Q5Entry38 {n : ℕ} (point : Spec.Input n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ (L : StaticData74 n) (i : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n)
    (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAtC (main38Ctx point L) m L i p ord prev rowS

public inductive BaselineEntry38 {n : ℕ} (point : Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | setup {σ : Store (wordWidth 96 n)} :
      SetupEntry point σ.memory → BaselineEntry38 point (setup74Program 128 128) σ
  | keys {σ : Store (wordWidth 96 n)} :
      KeysEntry38 point σ.memory → BaselineEntry38 point (geomKeys74 128) σ
  | produce {σ : Store (wordWidth 96 n)} :
      ProduceEntry38 point σ.memory → BaselineEntry38 point produce74 σ
  | inside {σ : Store (wordWidth 96 n)} :
      InsideEntry38 point σ.memory → BaselineEntry38 point smallInside74 σ
  | pairs {σ : Store (wordWidth 96 n)} :
      AllPairsEntry38 point σ.memory → BaselineEntry38 point (allPairs74 bfs74) σ
  | bfs {σ : Store (wordWidth 96 n)} :
      BfsEntry38 point σ.memory → BaselineEntry38 point bfs74 σ
  | row {σ : Store (wordWidth 96 n)} :
      RowEntry38 point σ.memory → BaselineEntry38 point (rowReport bfs74 128) σ
  | q5 {σ : Store (wordWidth 96 n)} :
      Q5Entry38 point σ.memory → BaselineEntry38 point q5TypedPiece74 σ

public theorem baselineEntry38_mem {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point st σ) : st ∈ baseUnits37 := by
  cases h <;> simp [baseUnits37]

public theorem baselineEntry38_closed {n : ℕ} (point : Spec.Input n) :
    Catalogue.ClosedIn baseUnits37 (BaselineEntry38 point) := by
  intro st σ h
  cases h <;> simp [baseUnits37]

public theorem main38Ctx_policy_check {n : ℕ} (point : Spec.Input n) (L : StaticData74 n) :
    (main38Ctx point L).Δ = p38Delta n ∧
    (main38Ctx point L).point = (fun i ↦ halfCoordinates (point i)) ∧
    (main38Ctx point L).E = L.E (UDG.Spec.unitDiskGraph point) :=
  ⟨rfl, rfl, rfl⟩

public theorem main38Ctx_eq_main37Ctx_of {n : ℕ} (point : Spec.Input n) (L : StaticData74 n)
    (h : p38Delta n = p37Delta n) : main38Ctx point L = main37Ctx point L := by
  unfold main38Ctx main37Ctx
  rw [h]

private theorem ne_of_fp38 {a b : Stmt} (h : a.fingerprint ≠ b.fingerprint) : a ≠ b :=
  fun e ↦ h (congrArg Stmt.fingerprint e)

private theorem fp38_setup :
    (setup74Program 128 128).fingerprint = [(1, 1, 0), (2, 4, 1), (1, 3, 1)] := by
  decide +kernel
private theorem fp38_keys :
    (geomKeys74 128).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 128)] := by
  decide +kernel
private theorem fp38_produce :
    produce74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 193)] := by
  decide +kernel
private theorem fp38_inside :
    smallInside74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 1, 1)] := by
  decide +kernel
private theorem fp38_pairs :
    (allPairs74 bfs74).fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 176)] := by
  decide +kernel
private theorem fp38_bfs : bfs74.fingerprint = [(1, 7, 193), (2, 0, 7), (1, 7, 40)] := by
  decide +kernel
private theorem fp38_row :
    (rowReport bfs74 128).fingerprint = [(1, 7, 136), (2, 1, 7), (1, 2, 0)] := by
  decide +kernel
private theorem fp38_q5 :
    q5TypedPiece74.fingerprint = [(1, 7, 178), (2, 0, 7), (1, 7, 173)] := by
  decide +kernel

local macro "np38_fp_absurd" : tactic => `(tactic|
  exact absurd ‹_ = _› (ne_of_fp38 (by
    simp only [fp38_setup, fp38_keys, fp38_produce, fp38_inside, fp38_pairs, fp38_bfs, fp38_row,
      fp38_q5]
    decide)))

local macro "np38_inv" : tactic => `(tactic| (cases ‹BaselineEntry38 _ _ _› <;>
  first | assumption | np38_fp_absurd))

section inversion

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry38.setup_inv (h : BaselineEntry38 point (setup74Program 128 128) σ) :
    SetupEntry point σ.memory := by
  generalize hu : setup74Program 128 128 = u at h
  np38_inv

public theorem BaselineEntry38.keys_inv (h : BaselineEntry38 point (geomKeys74 128) σ) :
    KeysEntry38 point σ.memory := by
  generalize hu : geomKeys74 128 = u at h
  np38_inv

public theorem BaselineEntry38.produce_inv (h : BaselineEntry38 point produce74 σ) :
    ProduceEntry38 point σ.memory := by
  generalize hu : produce74 = u at h
  np38_inv

public theorem BaselineEntry38.inside_inv (h : BaselineEntry38 point smallInside74 σ) :
    InsideEntry38 point σ.memory := by
  generalize hu : smallInside74 = u at h
  np38_inv

public theorem BaselineEntry38.pairs_inv (h : BaselineEntry38 point (allPairs74 bfs74) σ) :
    AllPairsEntry38 point σ.memory := by
  generalize hu : allPairs74 bfs74 = u at h
  np38_inv

public theorem BaselineEntry38.bfs_inv (h : BaselineEntry38 point bfs74 σ) :
    BfsEntry38 point σ.memory := by
  generalize hu : bfs74 = u at h
  np38_inv

public theorem BaselineEntry38.row_inv (h : BaselineEntry38 point (rowReport bfs74 128) σ) :
    RowEntry38 point σ.memory := by
  generalize hu : rowReport bfs74 128 = u at h
  np38_inv

public theorem BaselineEntry38.q5_inv (h : BaselineEntry38 point q5TypedPiece74 σ) :
    Q5Entry38 point σ.memory := by
  generalize hu : q5TypedPiece74 = u at h
  np38_inv

end inversion

end UDG.Ram

namespace BeyondImp038NPCatalogue

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp033Q5 BeyondImp033Prev BeyondImp033Bridge BeyondImp033Piece
  BeyondImp033Charge
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec
  BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec BeyondImp035Piece BeyondImp035DriverRd
  BeyondImp035Flags BeyondImp035Driver31 BeyondImp035Driver
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Batch BeyondImp036Acc
  BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call BeyondImp036Type BeyondImp036RoundType
  BeyondImp036Piece BeyondImp036Sparse BeyondImp036Driver
  BeyondImp037Param BeyondImp037Call BeyondImp037Views BeyondImp037Ledger BeyondImp037MaskedConv
  BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop
  BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037RoundType BeyondImp037Piece
  BeyondImp037Sparse BeyondImp037Driver BeyondImp037NPQ5Safe BeyondImp037NPTailSafe
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Piece BeyondImp038NsInit BeyondImp038Driver BeyondImp038Param
  BeyondImp038Stage UDG.Spec

variable {n : ℕ}

@[expose] public def Q5RuleC (Cat : CatOf38) (ctxOf : CtxOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n) (σ : Store (wordWidth 96 n)) (i : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)),
    Q5EntryAtC (ctxOf point L) σ.memory L i p ord prev rowS → Cat point q5TypedPiece74 σ

@[expose] public def RowRuleC (Cat : CatOf38) (ctxOf : CtxOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n) (σ : Store (wordWidth 96 n)) (c : Fin n)
    (P r k lo hi : ℕ) (nbr : Bool),
    RowEntryAtC (ctxOf point L) σ.memory L c P r k lo hi nbr → Cat point (rowReport bfs74 128) σ

@[expose] public def InsideRuleC (Cat : CatOf38) (ctxOf : CtxOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n) (σ : Store (wordWidth 96 n)) (p : Fin L.count),
    InsideEntryAtC (ctxOf point L) σ.memory L p → Cat point smallInside74 σ

@[expose] public def ViewsSafeC (Cat : CatOf38) (ctxOf : CtxOf38) (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    (u : Draws33 (ctxOf point L)) (j : Fin (ctxOf point L).rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j ans m →
    SafeAtG (Cat point) prog m

@[expose] public def SparseSafeC (Cat : CatOf38) (ctxOf : CtxOf38) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n) {u : Draws33 (ctxOf point L)}
    {j : Fin (ctxOf point L).rounds} {m : Mem (wordWidth 96 n)},
    BfsReady74 (ctxOf point L).point m → Keep37 (ctxOf point L) L u j m →
    DrawsAt33 (ctxOf point L) u m → Holds m 176 (j : ℕ) →
    depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n → (ctxOf point L).Δ ^ 2 ≤ n → 32 ≤ n →
    SafeAtG (Cat point) (sparseCache37 bfs74) m

public theorem q5EntryAtC_of_restricted {ctx : Section74Context n}
    {L : StaticData74 n} {i : ℕ} {p : Fin L.count} {ord : Fin n ≃ Fin n}
    {prev : Fin L.count → Fin n → Set (Fin n)} {rowS : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hi : i < ctx.σ)
    (hp : p ∈ selected35 ctx L) (st : Static74 m ctx L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (typed : ∀ x ∈ L.piece p, ctx.kind x + 1 = i + 1 →
      RunsOk31 ord (pieceGround74 ctx L p) (prev p x) (rowS x))
    (other : ∀ x ∈ L.piece p, ctx.kind x + 1 ≠ i + 1 → rowS x = [])
    (scratch : PieceScratch74 ctx L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card) :
    Q5EntryAtC ctx m L i p ord (fun p' ↦ maskPrev33 ctx.kind (i + 1) (prev p')) rowS := by
  have e := runsOk33_empty ord (pieceGround74 ctx L p)
  refine ⟨npos, hi, hp, st, src, fun x hx ↦ ?_, fun x hx ↦ ?_, scratch, c178, c182, c175⟩
  · by_cases hk : ctx.kind x + 1 = i + 1
    · exact ⟨(typed x hx hk).1, (typed x hx hk).2.1⟩
    · rw [other x hx hk]
      exact ⟨e.1, e.2.1⟩
  · by_cases hk : ctx.kind x + 1 = i + 1
    · simp only [maskPrev33, ite_eq_left hk]
      exact (typed x hx hk).2.2
    · simp only [maskPrev33, ite_eq_right hk]
      rw [other x hx hk]
      exact e.2.2

section Chain

variable {Cat : CatOf38} {ctxOf : CtxOf38}

public theorem ty38Front_safeC (hq5 : Q5RuleC Cat ctxOf) {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {t : Fin (ctxOf point L).σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (ctxOf point L) L)
    (base : Ty37Base (ctxOf point L) L u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v)) :
    SafeAtG (Cat point) ty37Front m := by
  have hSb := ty33_hSb bLo bHi
  obtain ⟨K, -, -, c182, -⟩ := id base
  unfold ty37Front

  refine SafeAtG.bind (stage37_keep37 K c182) (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₁ m₁ ⟨sS₁, -, K₁, -, F₁, -⟩
  have W₁ : ∀ a, stage33Writes n a → type33Writes n a := fun a h ↦ (ty33W_facts n a).2.2.2.2 h |>.1
  have base₁ := base.frame hSb F₁ W₁ K₁
  obtain ⟨-, plist₁, c178₁, c182₁, c181₁⟩ := id base₁

  have h1 := cv37T1_spec K₁ hp sS₁ (by unfold bankTable74 at bLo; omega) bHi plist₁ pfacts
    c178₁ c182₁ c181₁
  refine SafeAtG.bind h1 (SafeAtG.of_realFree_memSpec rfl h1) ?_
  rintro k₂ m₂ ⟨o3, ⟨l1, cn1, lr1, off1, scr1, r1, st1, -⟩, K₂, F₂, -⟩
  have W₂ : ∀ a, ty31CW n 1 a → type33Writes n a := fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id (base₁.frame hSb F₂ W₂ K₂)

  refine SafeAtG.unit fun σ hσ ↦ ?_
  subst hσ
  refine hq5 point L σ _ _ _ _ _ (q5EntryAtC_of_restricted (prev := fun p' v ↦
      clipRow74 (ctxOf point L) L j p' .previousFull v)
    npos t.isLt hp st1 l1 (fun v hv hk ↦ ?_) (fun v hv hk ↦ ?_) scr1 c178₂ c182₂ r1)
  · have hm : v ∈ typedMembers33 (ctxOf point L) L ((t : ℕ) + 1) p := by
      unfold typedMembers33; exact Finset.mem_filter.mpr ⟨hv, hk⟩
    exact ⟨(cn1 v hv).1, (cn1 v hv).2, lr1 v hm⟩
  · refine off1 v hv fun hm ↦ hk ?_
    unfold typedMembers33 at hm
    exact (Finset.mem_filter.mp hm).2

public theorem round38Type_safeC (hq5 : Q5RuleC Cat ctxOf) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (ctxOf point L)}
    {j : Fin (ctxOf point L).rounds}
    {t : Fin (ctxOf point L).σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (ctxOf point L) L)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (ctxOf point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v))
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (ctxOf point L) u j (prevType31 t))
          (pieceGround74 (ctxOf point L) L p)
          (clipRow74 (ctxOf point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 (ctxOf point L) L F₀ m)
    (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (Cat point) round38Type m := by
  have hSb := ty33_hSb bLo bHi
  have base : Ty37Base (ctxOf point L) L u j t p Sb prow m :=
    ⟨cur.keep, plist, c178, c182, c181⟩
  have hbig := word_big n
  have low := low_le_seg n
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round38Type
  refine SafeAtG.bind (ty37Front_spec rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts)
    (ty38Front_safeC hq5 npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, -⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  refine ty38Tail_safe (crow := crow) hbfs _ hp hΔ hSb pre (fun hpos ↦ ?_)
    (cur37_type33_frame hbfs cur F₁ K₁.static K₁.posClean)
    (cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc)
    (cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183)
    (cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 h) calls
  obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
  have cells := type74_cells cur.keep.static (ty33_canonC cfacts cbd)
  exact ⟨clist.of_same (s₁.mono (by have := ty33_slots n; omega)
    (by have := ty33_slots n; omega)), cfacts, cbd⟩

@[expose] public def Round38TypeSafeC (Cat : CatOf38) (ctxOf : CtxOf38)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : UDG.Spec.Input n) (L : StaticData74 n)
    (padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (ctxOf point L)) (j : Fin (ctxOf point L).rounds)
    (t : Fin (ctxOf point L).σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 (ctxOf point L) L → (ctxOf point L).Δ ^ 2 ≤ n →
    Cur37 Ready (ctxOf point L) L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (ctxOf point L) u j (prevType31 t))
          (pieceGround74 (ctxOf point L) L p)
          (clipRow74 (ctxOf point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    CacheFamilyOK38 (ctxOf point L) L F₀ m → (∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    SafeAtG (Cat point) prog m

public theorem round38Type_safeIC {C C1 ε : ℝ} (hq5 : Q5RuleC Cat ctxOf)
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38TypeSafeC Cat ctxOf Ready bfs T round38Type := by
  intro hbfs n point L padS u j t p Sb x₃ prow crow F₀ m npos hp hΔ cur bLo bHi plist pfacts
    hcrow c178 c182 c181 jc c183 cache calls
  exact round38Type_safeC hq5 rep Cpos C1pos lin Tq hbfs npos hp hΔ cur bLo bHi plist pfacts hcrow
    c178 c182 c181 jc c183 cache calls

set_option maxHeartbeats 400000 in

public theorem pc38Types_safeC
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hS : Round38TypeSafeC Cat ctxOf Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (ctxOf point L) L)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v))
    (keep : PieceKeep37 (ctxOf point L) L u j p Sb c ans prow m)
    (cur : Cur37 Ready (ctxOf point L) L padS u j m)
    (cache : CacheFamilyOK38 (ctxOf point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (Cat point) (pcTypes typeProg) m := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  unfold pcTypes
  refine SafeAtG.bind (storeConstCell_spec (k := 1) (dst := 182))
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₁ m₁ ⟨-, rfl⟩
  refine SafeAtG.bind (storeConstCell_spec (k := 36) (dst := 183))
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₂ m₂ ⟨-, rfl⟩
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  have cur₁ := cur37_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache f₀ fun a h ↦ by omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ r, r ≤ (ctxOf point L).σ ∧ Holds m' 183 r ∧
      Holds m' 182 ((ctxOf point L).σ - r + 1) ∧
      PieceKeep37 (ctxOf point L) L u j p Sb c ans prow m' ∧
      Cur37 Ready (ctxOf point L) L padS u j m' ∧
      ∃ (tr : Fin (ctxOf point L).σ → Type36Run n) (F : CacheFamily38),
        (∀ t : Fin (ctxOf point L).σ, (t : ℕ) < (ctxOf point L).σ - r →
          Type38Rec (Kof n) (ctxOf point L) L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin (ctxOf point L).σ, (t : ℕ) + 1 = (ctxOf point L).σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        CacheFamilyOK38 (ctxOf point L) L F m' ∧
        PieceTouch38 L F₀ F p ((ctxOf point L).σ - r))
    (by omega) (fun m' ⟨r, _, h183, _⟩ ↦ ⟨_, h183⟩) ?_ ?_
    ⟨(ctxOf point L).σ, le_rfl, by rw [σ36]; vr_read, by rw [Nat.sub_self]; vr_read, keep₁,
      cur₁, fun _ ↦ pc36Empty, F₀, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega),
      cache₁, PieceTouch38.refl _ _ _ _⟩
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, F, okd, slots, cache', touch'⟩ cell nz
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega⟩
    have hlt : (ctxOf point L).σ - (r + 1) < (ctxOf point L).σ := by omega
    refine (PostOn.of_memSpec (pc38TypesBody_spec hT hbfs
      ⟨(ctxOf point L).σ - (r + 1), hlt⟩ (r := r) npos hp hΔ bLo bHi pfacts
      keep' cur' (tr := tr) (fun t' h ↦ okd t' h) (fun t' h ↦ slots t' h) cache' touch' calls
      h182 h183)).mono ?_
    rintro m₂ ⟨-, rn, F₂, ok, l7, keep₂, cur₂, h182', h183', cache₂, touch₂, -, -⟩
    have e1 : (ctxOf point L).σ - r = (ctxOf point L).σ - (r + 1) + 1 := by omega
    refine ⟨r, by omega, h183', by rw [e1]; exact h182', keep₂, cur₂,
      Function.update tr ⟨(ctxOf point L).σ - (r + 1), hlt⟩ rn, F₂, fun t'' h'' ↦ ?_,
      fun t'' h'' ↦ ?_, cache₂, by rw [e1]; exact touch₂⟩
    · by_cases hq : t'' = ⟨(ctxOf point L).σ - (r + 1), hlt⟩
      · subst hq; rw [Function.update_self]; exact ok
      · rw [Function.update_of_ne hq]
        refine okd t'' ?_
        have : (t'' : ℕ) ≠ (ctxOf point L).σ - (r + 1) := fun e ↦ hq (Fin.ext e)
        omega
    · have hq : t'' = ⟨(ctxOf point L).σ - (r + 1), hlt⟩ :=
        Fin.ext (by show (t'' : ℕ) = (ctxOf point L).σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact l7
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, F, okd, slots, cache', touch'⟩ cell nz
    obtain ⟨-, plist', c176', c178', -, c181', -⟩ := keep'
    have tlt : (ctxOf point L).σ - r < (ctxOf point L).σ := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega
    obtain ⟨t, ht⟩ : ∃ t : Fin (ctxOf point L).σ, (t : ℕ) = (ctxOf point L).σ - r :=
      ⟨⟨_, tlt⟩, rfl⟩
    have touchT : PieceTouch38 L F₀ F p t := by rw [ht]; exact touch'
    exact SafeAtG.seq (hS hbfs point L padS u j t p Sb r prow (prevCum38 tr t) F m' npos hp hΔ
      cur' bLo bHi plist' pfacts
      (pc38_prem t (fun t' h ↦ okd t' (by omega)) (fun t' h ↦ slots t' (by omega)))
      c178' (by rw [ht]; exact h182) c181' c176' h183 cache'
      (fun g ↦ by rw [touchT.cur g]; exact calls _ _)) (P := fun _ ↦ True)
      (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece38Of_safeC
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hS : Round38TypeSafeC Cat ctxOf Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T)
    {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (_hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (ctxOf point L) L)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (ctxOf point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v))
    (_cLo : bankTable74 n ≤ c)
    (_cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans)
    (cache : CacheFamilyOK38 (ctxOf point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (Cat point) (piece38Of typeProg) m := by
  have hbig := word_big n
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have K := cur.keep
  obtain ⟨rF, hjw⟩ := pc_rFits35 K.static npos hp j
  have keep0 : PieceKeep37 (ctxOf point L) L u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece38Of piece37Of pieceWith

  refine SafeAtG.bind (pc38Types_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi
      pfacts keep0 cur cache calls)
    (pc38Types_safeC (Ps := Ps) (padD := padD) hT hS hbfs npos hp hΔ bLo bHi pfacts keep0 cur
      cache calls) ?_
  rintro k₁ m₁ ⟨-, -, -, -, -, ⟨K₁, plist₁, h176₁, h178₁, -, h181₁, -⟩, -, c182₁, -⟩

  have h2 := cv37P2_spec K₁ hp (le_trans (Nat.le_add_right _ _) bLo) bHi plist₁
    pfacts h178₁ c182₁ h181₁
  refine SafeAtG.bind h2 (SafeAtG.of_realFree_memSpec rfl h2) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, -, -, scr13, -, st₂, -⟩, -, f₂, -⟩
  have g2 : ∀ a x, Holds m₁ a x → 176 ≤ a ∧ a < 182 → Holds m₂ a x := fun a x h ha ↦
    (f₂.read (by omega) fun hw ↦ by have := cw2_num n a hw; omega).trans h

  have h3 := pc31Step13_spec st₂ j p (ordC33 (ctxOf point L) u j
    (lastType (ctxOf point L))) o13 cn13 l13 (by omega) (g2 _ _ h176₁ (by omega))
    (g2 _ _ h178₁ (by omega)) scr13
  exact SafeAtG.seq (SafeAtG.of_realFree_memSpec rfl h3) (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece38_safeC {C C1 ε : ℝ} (hq5 : Q5RuleC Cat ctxOf)
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (ctxOf point L) L)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (ctxOf point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans)
    (cache : CacheFamilyOK38 (ctxOf point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (Cat point) piece38 m :=
  piece38Of_safeC (cg := 0) (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ [])
    (round38Type_meets rep Cpos C1pos lin Tq Ready bfs T)
    (round38Type_safeIC hq5 rep Cpos C1pos lin Tq Ready bfs T) hbfs c176 hans npos hp hΔ cur bLo bHi
    plist pfacts cLo cHi c178 c181 c180 c208 cache calls

@[expose] public def Round38PieceSafeC (Cat : CatOf38) (ctxOf : CtxOf38)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (padS : ℕ → (Fin ((ctxOf point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (ctxOf point L)) (j : Fin (ctxOf point L).rounds) (p : Fin L.count)
    (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 (ctxOf point L) L → (ctxOf point L).Δ ^ 2 ≤ n →
    Cur37 Ready (ctxOf point L) L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p)
      (clipRow74 (ctxOf point L) L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    CacheFamilyOK38 (ctxOf point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    SafeAtG (Cat point) prog m

@[expose] public def Round38DriverSafeC (Cat : CatOf38) (ctxOf : CtxOf38) (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    (u : Draws33 (ctxOf point L)) (j j' : Fin (ctxOf point L).rounds) (ans : ℕ)
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (ctxOf point L).Δ ^ 2 ≤ n → (j : ℕ) < (ctxOf point L).activeRounds →
    (j' : ℕ) = j + 1 → Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j ans m →
    CacheFamilyOK38 (ctxOf point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ j) →
    SafeAtG (Cat point) prog m

@[expose] public def Rounds38LoopSafeC (Cat : CatOf38) (ctxOf : CtxOf38) (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    (u : Draws33 (ctxOf point L)) (j0 : Fin (ctxOf point L).rounds) (ans0 : ℕ)
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → (ctxOf point L).Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j0 ans0 m →
    CacheFamilyOK38 (ctxOf point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a = 0) →
    SafeAtG (Cat point) prog m

public theorem round38PieceSafe_piece38C {C C1 ε : ℝ} (hq5 : Q5RuleC Cat ctxOf)
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) : Round38PieceSafeC Cat ctxOf Ready bfs T piece38 := by
  intro hbfs n point L padS u j p Sb c ans prow F₀ m c176 hans npos hp hΔ cur bLo bHi plist
    pfacts cLo cHi c178 c181 c180 c208 cache calls
  exact piece38_safeC hq5 rep Cpos C1pos lin Tq hbfs c176 hans npos hp hΔ cur bLo bHi plist pfacts
    cLo cHi c178 c181 c180 c208 cache calls

set_option maxHeartbeats 1000000 in

public theorem dr38Large_safeC
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (hS : Round38PieceSafeC Cat ctxOf Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ} {F₀ : CacheFamily38}
    (npos : 0 < n) (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (hp : p ∈ selected35 (ctxOf point L) L)
    (cur : Cur37 Ready (ctxOf point L) L (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 (ctxOf point L) L m (bank74 j)
      (prevOrder33 (ctxOf point L) u j)
      (fun p v ↦ clipRow74 (ctxOf point L) L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n)
    (cache : CacheFamilyOK38 (ctxOf point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (Cat point) (dr31Large pieceProg) m := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have nv : regionBase n .next = 10 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have pc := p.isLt
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  unfold dr31Large
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  ·
    have c0 : Holds m 176 0 := by
      have h := h176
      rw [hj0] at h
      exact h
    have ow : OrderWords31 m (lay31OrdSlot n 0) (prevOrder33 (ctxOf point L) u j) :=
      K.orders.1
    have hI : MemSpec (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) m fun k m' ↦
        ∃ k₀, k = k₀ + 4 ∧ (RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
          (startRow74 (prevOrder33 (ctxOf point L) u j) (pieceGround74 (ctxOf point L) L p)
            (ctxOf point L).E (ctxOf point L).Δ)) ∧
        Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' (ctxOf point L) L ∧
        FrameOn (dr38W0 n) m m' ∧ k₀ ≤ 169 * n + 185 * (L.piece p).card + 618) := by
      refine rd_ite_zero c0 ?_ (by omega)
      refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · unfold dr38W0; omega
      · unfold dr38W0; omega
    refine SafeAtG.bind hI (SafeAtG.of_realFree_memSpec rfl hI) ?_
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, st₁, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p (prevOrder33 (ctxOf point L) u j)
      (pieceGround74 (ctxOf point L) L p) (ctxOf point L).E (ctxOf point L).Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ dr38W0 n a := fun a ha ↦ by
      unfold dr38W0; omega
    have cur₁ : Cur37 Ready (ctxOf point L) L (fun _ _ ↦ []) u j m₁ :=
      cur37_glue hbfs cur F₁ fun a h ↦ by unfold dr38W0 at h; omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by unfold dr38W0 at h; omega
    exact hS hbfs point L (fun _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 (prevOrder33 (ctxOf point L) u j) (pieceGround74 (ctxOf point L) L p)
        (ctxOf point L).E (ctxOf point L).Δ) F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hΔ cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 (prevOrder33 (ctxOf point L) u j) v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega))) cache₁ calls
  ·
    have hjw : (j : ℕ) < 2 ^ wordWidth 96 n := by
      have := j.isLt
      have hΔ' := selected35_delta_le_n st.valid.bd_inj hp
      have hr : (ctxOf point L).rounds = 5 * (ctxOf point L).Δ + 1 := rfl
      omega
    obtain ⟨o, row, hptr, oLo, oHi, lst, facts⟩ := hbank hjpos p hp
    obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
    have d233 : Holds m 233 (regionBase n .persist) := dB .persist
    have d234 : Holds m 234 (regionBase n .next) := dB .next
    have bj := rd_bankBase n j
    unfold bankTable74 at oLo
    have hI : MemSpec (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) m fun k m' ↦
        ∃ k₀, k = k₀ + 3 ∧ (Holds m' 181
          ((if (j : ℕ) % 2 = 0 then regionBase n .persist else regionBase n .next) + o) ∧
        FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k₀ ≤ 70) :=
      rd_ite_nonzero h176 hjpos hjw
        (rdLoad_spec (o := o) (by omega) hjw (by omega) (by omega) (by omega)
          (by omega) h176 h178 d233 d234 (by rw [← bj]; exact hptr)) (by omega)
    refine SafeAtG.bind hI (SafeAtG.of_realFree_memSpec rfl hI) ?_
    rintro k₁ m₁ ⟨k₀, rfl, h181, F₁, ck₁⟩
    rw [← bj] at h181
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    have cur₁ : Cur37 Ready (ctxOf point L) L (fun _ _ ↦ []) u j m₁ :=
      cur37_glue hbfs cur F₁ fun a h ↦ by omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
    exact hS hbfs point L (fun _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hΔ
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega)) cache₁ calls

set_option maxHeartbeats 1000000 in

public theorem dr38Body_safeC
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hbfs : BfsSeeds74 Ready bfs T) (hS : Round38PieceSafeC Cat ctxOf Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38} (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n) (hΔn : (ctxOf point L).Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (ctxOf point L) L mv (bank74 j)
      (prevOrder33 (ctxOf point L) u j)
      (fun p v ↦ clipRow74 (ctxOf point L) L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv38 Ready Kof cgP (ctxOf point L) L u j ans mv F₀ (r + 1) m a) :
    SafeAtG (Cat point) (dr35Body pieceProg) m := by
  obtain ⟨hr, h179, h178, cur, Fm, D, F, done, h180, h208, cache, touch, -⟩ := inv
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 touch
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold Fm v176 (by omega) fun h ↦ h.elim
    (fun h ↦ (rdWL36_off h).1 (by omega)) (fun h ↦ by rw [arenaW38_iff] at h; omega)
  have hcells : ∀ q ∈ donePieces35 (ctxOf point L) L p0, pieceCells36 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid (ctxOf point L) q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces35 (ctxOf point L) L p0 := pp ▸ rd_not_mem_done_self35 p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces35 (ctxOf point L) L p0) notp
    (fun q ↦ pieceCells36 L q (D q)) hcells (c := rdOff36 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr35Body
  refine SafeAtG.bind (rdFlag35_spec st hΔn p c178) rdFlag35_safe ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  refine SafeAtG.seq ?_ (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)
  have cur₁ : Cur37 Ready (ctxOf point L) L (fun _ _ ↦ []) u j m₁ :=
    cur37_glue hbfs cur F₁ fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
  have FW₁ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₁ :=
    Fm.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
  by_cases hl : p ∈ selected35 (ctxOf point L) L
  · rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 (ctxOf point L) L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 (ctxOf point L) L m₁ (bank74 j)
        (prevOrder33 (ctxOf point L) u j)
        (fun p v ↦ clipRow74 (ctxOf point L) L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩)
          (fun h ↦ by rw [arenaW38_iff] at h; omega)) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun _ ↦ ?_
    exact dr38Large_safeC hbfs hS npos hΔ hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
      (rd_hold F₁ h176 (by omega) (by omega)) g178
      (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans'
      cache₁ fun t g ↦ calls38_of_round (j := j) (touch.calls_le hcalls t g) hΔ h32
  · rw [ite_eq_right hl] at h150
    exact SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun h ↦ (h (by simp)).elim

public theorem dr38Loop_safeC
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) (hS : Round38PieceSafeC Cat ctxOf Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38} (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n) (hΔn : (ctxOf point L).Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (ctxOf point L) L mv (bank74 j)
      (prevOrder33 (ctxOf point L) u j)
      (fun p v ↦ clipRow74 (ctxOf point L) L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv38 Ready Kof cgP (ctxOf point L) L u j ans mv F₀ L.count m 0) :
    SafeAtG (Cat point) (whileCell 179 (dr35Body pieceProg)) m := by
  have hbig := word_big n
  have pos : ∀ {r a m'} {v : BitVec (wordWidth 96 n)},
      RdInv38 Ready Kof cgP (ctxOf point L) L u j ans mv F₀ r m' a →
      m' (BitVec.ofNat _ 179) = some (.word v) → v ≠ 0 → ∃ r', r = r' + 1 := by
    intro r a m' v h cell nz
    refine ⟨r - 1, ?_⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      rw [h.2.1] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell
    (Inv := fun m' ↦ ∃ r a, RdInv38 Ready Kof cgP (ctxOf point L) L u j ans mv F₀ r m' a)
    (by omega) (fun m' ⟨r, a, h⟩ ↦ ⟨_, h.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (dr38Body_spec hP hbfs ha npos h32 hΔ hΔn hans v176 vbank hcalls
      h)).mono fun _ ⟨k, h'⟩ ↦ ⟨r', _, h'⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact dr38Body_safeC hbfs hS npos h32 hΔ hΔn hans v176 vbank hcalls h

set_option maxHeartbeats 1000000 in

public theorem round38DriverOf_safeC {viewsProg pieceProg : Stmt} {T : ℕ → ℕ}
    {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round37ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T viewsProg cgV)
    (hP : Round38PieceSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg Kof cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hVS : ViewsSafeC Cat ctxOf viewsProg) (hSC : SparseSafeC Cat ctxOf)
    (hPS : Round38PieceSafeC Cat ctxOf (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg) :
    Round38DriverSafeC Cat ctxOf (round38DriverOf viewsProg bfs74 pieceProg) := by
  intro n point L raw u j j' ans F₀ m h32 hΔ hj hj' h176 hans rs cache hcalls
  have npos : 0 < n := by omega
  have hΔn : (ctxOf point L).Δ ≤ n := delta_le_of_sq_le hΔ
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have banks := rd_banks n j
  have hd := depth36_of_state rs npos
  unfold round38DriverOf round37DriverOf
  refine SafeAtG.bind (hV hbfs (ctxOf point L) L raw u j ans m npos h176 rs)
    (hVS point L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, K0, FV, ckV⟩
  have cN := rsV.static.valid.count_le
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)
  have cacheV := cacheFamilyOK38_frame_low cache FV fun a h ↦
    BeyondImp038Driver.round31_low38 (views31_round31_38 h)
  refine SafeAtG.bind (sparseCache37_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32)
    (hSC point L rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
  have cacheC := cacheFamilyOK38_frame_low cacheV FC fun a h ↦
    BeyondImp038Driver.round31_low38 (sparseCache36Writes_facts h).1
  have stC := curC.keep.static
  obtain ⟨dN, -, -, -, -⟩ := stC.dirs.dir
  have d204 : Holds mc 204 L.count := stC.dirs.pieces
  have d193 : Holds mc 193 n := dN
  have c176 : Holds mc 176 j := keepC 176 j le_rfl (by norm_num) (by norm_num) (by norm_num) v176
  have c208 : Holds mc 208 ans :=
    keepC 208 ans (by norm_num) (by norm_num) (by norm_num) (by norm_num) rsV.answer
  have bankC : 0 < (j : ℕ) → BankRows35 (ctxOf point L) L mc (bank74 j)
      (prevOrder33 (ctxOf point L) u j)
      (fun p v ↦ clipRow74 (ctxOf point L) L j p .previousFull v) := fun hjp ↦
    rd_bankRows_frame35 (rsV.persist hjp) FC
      (fun a l u h ↦ (sparseCache36Writes_facts h).2.2.2.2.1 ⟨by omega, by omega⟩) (by omega) cN
  refine SafeAtG.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204)
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega)))
  have curI : Cur37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L
      (fun _ _ ↦ []) u j mI := cur37_glue hbfs curC FI fun a h ↦ by omega
  have cacheI := cacheFamilyOK38_frame_low cacheC FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgP (ctxOf point L) L
      u j ans mc F₀ L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy (ctxOf point L), F₀, ?_, ?_, ?_, cacheI,
      RoundTouch38.refl _ _ _, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero35] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff36
      rw [rd_done_zero35, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero35, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · rw [Nat.sub_self, rd_done_zero35, Finset.sum_empty]
  exact SafeAtG.seq (dr38Loop_safeC hP hbfs hR hPS npos h32 hΔ hΔn hans c176 bankC hcalls inv0)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem rounds38Of_safeC {bfs drv : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74}
    {cgV cgP : ℕ}
    (hD : Round38DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T Kof drv cgV cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hDS : Round38DriverSafeC Cat ctxOf drv) : Rounds38LoopSafeC Cat ctxOf (rounds31Of drv) := by
  intro n point L raw u j0 ans0 F₀ m h32 hj0 hans hΔ2 rs cache h0
  beta_reduce at *
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt (ctxOf point L) hΔ
  have hr := (ctxOf point L).activeRounds_succ_le_rounds
  have d203 : Holds m 203 (ctxOf point L).activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine SafeAtG.bind (rlInit_spec (by omega) d203) (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (ctxOf point L) L
      raw u ans0 F₀ m (ctxOf point L).activeRounds mI 0 := by
    have z : ∑ jj : Fin (ctxOf point L).rounds, (if (jj : ℕ) < 0 then
        round38MachineCost cgV cgP T (ctxOf point L) L u jj
          ((fun _ _ ↦ Piece36Run.dummy (ctxOf point L)) jj) else 0) = 0 :=
      Finset.sum_eq_zero fun jj _ ↦ by simp
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono fun a h ↦ Or.inl (rl_sub_tail31 a h),
      fun _ _ ↦ Piece36Run.dummy _, F₀, fun jj h ↦ absurd h (by omega),
      cacheFamilyOK38_frame_low cache FI fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
      fun t g ↦ (h0 t g).le, by rw [z]⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI
  have pos : ∀ {i a m'} {v : BitVec (wordWidth 96 n)},
      RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (ctxOf point L) L raw u
        ans0 F₀ m i m' a →
      m' (BitVec.ofNat _ 177) = some (.word v) → v ≠ 0 → ∃ i', i = i' + 1 := by
    intro i a m' v h cell nz
    obtain ⟨d, -, h177, -⟩ := h
    refine ⟨i - 1, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [h177] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i a, RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      Kof cgV cgP T (ctxOf point L) L raw u ans0 F₀ m i m' a)
    (by omega) (fun m' ⟨i, a, h⟩ ↦ ⟨_, h.choose_spec.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (rl_step38 hD hbfs hR h32 hΔ2 h)).mono
      fun _ ⟨k, h'⟩ ↦ ⟨i', _, h'⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    obtain ⟨d, hd, h177, h176, hst, hlt, -, Ds, F, -, cacheR, callsR, -⟩ := h
    obtain ⟨jd, hjd⟩ : ∃ jd : Fin (ctxOf point L).rounds, (jd : ℕ) = d :=
      ⟨⟨d, by omega⟩, rfl⟩
    subst hjd
    obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin (ctxOf point L).rounds, (jd' : ℕ) = jd + 1 :=
      ⟨⟨jd + 1, by omega⟩, rfl⟩
    unfold rlBody
    exact SafeAtG.seq (hDS point L raw u jd jd' _ F m' h32 hΔ2 (by beta_reduce; omega) hjd' h176 hlt
      (hst jd rfl) cacheR callsR)
      (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
      fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem round38Driver_safeC (hq5 : Q5RuleC Cat ctxOf)
    (hVS : ViewsSafeC Cat ctxOf (round37Views bfs74)) (hSC : SparseSafeC Cat ctxOf)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) : Round38DriverSafeC Cat ctxOf round38Driver :=
  round38DriverOf_safeC (round37Views_meets (cg := cgV33) (by unfold cgV33; omega))
    (piece38_spec cgP37_facts.1 rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74
      (bfsSteps74 bs74CB))
    bfs74_seeds bfsReady74_ansFrame hVS hSC
    (round38PieceSafe_piece38C hq5 rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74 (bfsSteps74 bs74CB))

public theorem rounds38_safeC (hq5 : Q5RuleC Cat ctxOf)
    (hVS : ViewsSafeC Cat ctxOf (round37Views bfs74)) (hSC : SparseSafeC Cat ctxOf)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) : Rounds38LoopSafeC Cat ctxOf rounds38 :=
  rounds38Of_safeC (round38Driver_spec cgP37_facts.1 rep Cpos C1pos lin)
    bfs74_seeds bfsReady74_ansFrame (round38Driver_safeC hq5 hVS hSC rep Cpos C1pos lin)

public theorem nsInit_rounds38_safeC (hq5 : Q5RuleC Cat ctxOf)
    (hVS : ViewsSafeC Cat ctxOf (round37Views bfs74)) (hSC : SparseSafeC Cat ctxOf)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {point : Input n} {L : StaticData74 n}
    (raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool)
    (u : Draws33 (ctxOf point L)) (j0 : Fin (ctxOf point L).rounds) (ans0 : ℕ)
    {m : Mem (wordWidth 96 n)} (hn : 32 ≤ n) (hj : (j0 : ℕ) = 0)
    (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : (ctxOf point L).Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j0
      ans0 m) :
    SafeAtG (Cat point) (.seq nsInitAll38 rounds38) m := by
  refine SafeAtG.bind (nsInitAll38_spec hn hΔ rs.static)
    (nsInitAll38_safe (Cat point) hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, -, F1, -⟩
  exact rounds38_safeC hq5 hVS hSC rep Cpos C1pos lin point L raw u j0 ans0 CacheFamily38.init m1 hn hj hans hΔ
    (roundState36_nsInit38 hn hj rs F1) ok fun _ _ ↦ rfl

end Chain

end BeyondImp038NPCatalogue

namespace BeyondImp038NPCatalogue

open BaselineAudit ImproveAudit UDG.Ram UDG.Spec BeyondImp033Spec BeyondImp033Views
  BeyondImp033Layout BeyondImp033Selw BeyondImp035Partition BeyondImp035Spec BeyondImp036Driver
  BeyondImp037Param BeyondImp037Views BeyondImp037Sparse BeyondImp037Piece BeyondImp037Driver
  BeyondImp038Param BeyondImp038Type BeyondImp038Piece BeyondImp038Driver BeyondImp038Stage

public theorem q5Rule38 :
    Q5RuleC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  fun _point L _σ i p ord prev rowS h ↦ .q5 ⟨L, i, p, ord, prev, rowS, h⟩

public theorem rowRule38 :
    RowRuleC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  fun _point L _σ c P r k lo hi nbr h ↦ .row ⟨L, c, P, r, k, lo, hi, nbr, h⟩

public theorem insideRule38 :
    InsideRuleC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  fun _point L _σ p h ↦ .inside ⟨L, p, h⟩

public theorem q5Rule37 :
    Q5RuleC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  fun _point L _σ i p ord prev rowS h ↦ .q5 ⟨L, i, p, ord, prev, rowS, q5EntryAt37_iff.mp h⟩

public theorem rowRule37 :
    RowRuleC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  fun _point L _σ c P r k lo hi nbr h ↦
    .row ⟨L, c, P, r, k, lo, hi, nbr, rowEntryAt37_iff.mp h⟩

public theorem viewsSafe37 :
    ViewsSafeC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L)
      (round37Views bfs74) :=
  fun point L raw u j ans m hn jc rs ↦
    BeyondImp037NPDriverSafe.round37Views_safe37 point L raw u j ans m hn jc rs

public theorem sparseSafe37 :
    SparseSafeC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  fun {_n} _point _L {_u _j _m} rd K dw jc hd hΔ h32 ↦
    BeyondImp037NPSparseSafe.sparseCache37_safe rd K dw jc hd hΔ h32

public theorem loop38SafeAtC {Cat : CatOf38} {ctxOf : CtxOf38} (hq5 : Q5RuleC Cat ctxOf)
    (hVS : ViewsSafeC Cat ctxOf (round37Views bfs74)) (hSC : SparseSafeC Cat ctxOf)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) : Loop38SafeAt Cat ctxOf :=
  fun _point _L raw u j0 ans0 _m hn hj hans hΔ rs ↦
    nsInit_rounds38_safeC hq5 hVS hSC rep Cpos C1pos lin raw u j0 ans0 hn hj hans hΔ rs

public theorem loop38SafeAt_main37Ctx_viaC {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Loop38SafeAt (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  loop38SafeAtC q5Rule37 viewsSafe37 sparseSafe37 rep Cpos C1pos lin

public theorem loop38SafeAt_main38Ctx_of
    (hVS : ViewsSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      (round37Views bfs74))
    (hSC : SparseSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L))
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Loop38SafeAt (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  loop38SafeAtC q5Rule38 hVS hSC rep Cpos C1pos lin

public theorem cont38RestSafe_main38_of
    (hVS : ViewsSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      (round37Views bfs74))
    (hSC : SparseSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L))
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Cont38RestSafe (fun point ↦ BaselineEntry38 point) :=
  cont38RestSafe_of (loop38SafeAt_main38Ctx_of hVS hSC rep Cpos C1pos lin)

public theorem round38Driver_safe38_of
    (hVS : ViewsSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      (round37Views bfs74))
    (hSC : SparseSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L))
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Round38DriverSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      round38Driver :=
  round38Driver_safeC q5Rule38 hVS hSC rep Cpos C1pos lin

public theorem piece38_safe38 {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (Tq : ℕ → ℕ)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) :
    Round38PieceSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      Ready bfs T piece38 :=
  round38PieceSafe_piece38C q5Rule38 rep Cpos C1pos lin Tq Ready bfs T

public theorem round38Type_safe38 {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (Tq : ℕ → ℕ)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) :
    Round38TypeSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      Ready bfs T round38Type :=
  round38Type_safeIC q5Rule38 rep Cpos C1pos lin Tq Ready bfs T

end BeyondImp038NPCatalogue

#print axioms UDG.Ram.insideEntryAt37_iff
#print axioms UDG.Ram.bfsEntryAt37_iff
#print axioms UDG.Ram.rowEntryAt37_iff
#print axioms UDG.Ram.q5EntryAt37_iff
#print axioms UDG.Ram.baselineEntry38_mem
#print axioms UDG.Ram.baselineEntry38_closed
#print axioms UDG.Ram.main38Ctx_policy_check
#print axioms UDG.Ram.main38Ctx_eq_main37Ctx_of
#print axioms UDG.Ram.BaselineEntry38.setup_inv
#print axioms UDG.Ram.BaselineEntry38.keys_inv
#print axioms UDG.Ram.BaselineEntry38.produce_inv
#print axioms UDG.Ram.BaselineEntry38.inside_inv
#print axioms UDG.Ram.BaselineEntry38.pairs_inv
#print axioms UDG.Ram.BaselineEntry38.bfs_inv
#print axioms UDG.Ram.BaselineEntry38.row_inv
#print axioms UDG.Ram.BaselineEntry38.q5_inv
#print axioms BeyondImp038NPCatalogue.q5EntryAtC_of_restricted
#print axioms BeyondImp038NPCatalogue.ty38Front_safeC
#print axioms BeyondImp038NPCatalogue.round38Type_safeC
#print axioms BeyondImp038NPCatalogue.round38Type_safeIC
#print axioms BeyondImp038NPCatalogue.pc38Types_safeC
#print axioms BeyondImp038NPCatalogue.piece38Of_safeC
#print axioms BeyondImp038NPCatalogue.piece38_safeC
#print axioms BeyondImp038NPCatalogue.round38PieceSafe_piece38C
#print axioms BeyondImp038NPCatalogue.dr38Large_safeC
#print axioms BeyondImp038NPCatalogue.dr38Body_safeC
#print axioms BeyondImp038NPCatalogue.dr38Loop_safeC
#print axioms BeyondImp038NPCatalogue.round38DriverOf_safeC
#print axioms BeyondImp038NPCatalogue.rounds38Of_safeC
#print axioms BeyondImp038NPCatalogue.round38Driver_safeC
#print axioms BeyondImp038NPCatalogue.rounds38_safeC
#print axioms BeyondImp038NPCatalogue.nsInit_rounds38_safeC
#print axioms BeyondImp038NPCatalogue.q5Rule38
#print axioms BeyondImp038NPCatalogue.rowRule38
#print axioms BeyondImp038NPCatalogue.insideRule38
#print axioms BeyondImp038NPCatalogue.q5Rule37
#print axioms BeyondImp038NPCatalogue.rowRule37
#print axioms BeyondImp038NPCatalogue.viewsSafe37
#print axioms BeyondImp038NPCatalogue.sparseSafe37
#print axioms BeyondImp038NPCatalogue.loop38SafeAtC
#print axioms BeyondImp038NPCatalogue.loop38SafeAt_main37Ctx_viaC
#print axioms BeyondImp038NPCatalogue.loop38SafeAt_main38Ctx_of
#print axioms BeyondImp038NPCatalogue.cont38RestSafe_main38_of
#print axioms BeyondImp038NPCatalogue.round38Driver_safe38_of
#print axioms BeyondImp038NPCatalogue.piece38_safe38
#print axioms BeyondImp038NPCatalogue.round38Type_safe38
