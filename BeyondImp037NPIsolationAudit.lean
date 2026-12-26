module

public import BeyondImp037NPCatalogueAudit
public import BeyondImp036NPIsolationAudit

set_option autoImplicit false

namespace UDG.Ram

open BaselineAudit BeyondImp035Param BeyondImp035Partition BeyondImp037Param
  BeyondImp037SmallTree BeyondImp037NPSmallSafe

public inductive NPUnit37
  | setup
  | keys
  | produce
  | inside
  | pairs
  | bfs
  | row
  | q5

@[expose] public def NPUnit37.stmt : NPUnit37 → Stmt
  | .setup => setup74Program 128 128
  | .keys => geomKeys74 128
  | .produce => produce74
  | .inside => smallInside74
  | .pairs => allPairs74 bfs74
  | .bfs => bfs74
  | .row => rowReport bfs74 128
  | .q5 => q5TypedPiece74

public theorem NPUnit37.stmt_mem (u : NPUnit37) : u.stmt ∈ baseUnits37 := by
  cases u <;> simp [NPUnit37.stmt, baseUnits37]

@[expose] public def NPUnit37.inputBase (n : ℕ) : NPUnit37 → ℕ
  | .setup => 0
  | _ => regionBase n .input

@[expose] public noncomputable def NPUnit37.inputPoint {n : ℕ} (point : Spec.Input n) :
    NPUnit37 → Spec.Input n
  | .setup => point
  | _ => fun i ↦ halfCoordinates (point i)

@[expose] public def NPUnit37.footprint (n : ℕ) (u : NPUnit37) : Set (BitVec (wordWidth 96 n)) :=
  inputCells (wordWidth 96 n) (u.inputBase n) n

@[expose] public noncomputable def eraseU37 {n : ℕ} (u : NPUnit37) (σ : Store (wordWidth 96 n)) :
    Store (wordWidth 96 n) :=
  σ.eraseTo (u.footprint n)

public theorem eraseU37_sub {n : ℕ} (u : NPUnit37) (σ : Store (wordWidth 96 n)) :
    (eraseU37 u σ).Sub σ :=
  Store.eraseTo_sub _ σ

@[expose] public def NPUnit37.toU35 : NPUnit37 → NPUnit35
  | .setup => .setup
  | .keys => .keys
  | .produce => .produce
  | .inside => .sm
  | .pairs => .pairs
  | .bfs => .bfs
  | .row => .row
  | .q5 => .q5

public theorem eraseU37_eq_eraseU35 {n : ℕ} (u : NPUnit37) (σ : Store (wordWidth 96 n)) :
    eraseU37 u σ = eraseU35 u.toU35 σ := by
  cases u <;> rfl

public theorem NPUnit37.stmt_eq_toU35 (u : NPUnit37) (hu : u ≠ .inside) :
    u.stmt = u.toU35.stmt := by
  cases u <;> first | rfl | exact absurd rfl hu

public theorem eraseU37_inside {n : ℕ} (σ : Store (wordWidth 96 n)) :
    eraseU37 .inside σ = eraseIn37 σ := rfl

public theorem BaselineEntry37.exists_unit {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry37 point st σ) :
    ∃ u : NPUnit37, st = u.stmt := by
  cases h
  exacts [⟨.setup, rfl⟩, ⟨.keys, rfl⟩, ⟨.produce, rfl⟩, ⟨.inside, rfl⟩, ⟨.pairs, rfl⟩,
    ⟨.bfs, rfl⟩, ⟨.row, rfl⟩, ⟨.q5, rfl⟩]

section entries

variable {n : ℕ} {point : Spec.Input n} {m e : Mem (wordWidth 96 n)}

public theorem SetupDir37X.kept {w n : ℕ} {m e : Mem w} (h : SetupDir37X m n)
    (hw : WordsKept m e) : SetupDir37X e n :=
  ⟨⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩,
    Dir31Extra.kept h.extra hw⟩

public theorem KeysEntry37.kept (h : KeysEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : KeysEntry37 point e :=
  ⟨h.pos, SetupDir37X.kept h.setup hw, InputAt.kept h.input hw hi⟩

public theorem ProduceEntry37.kept (h : ProduceEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : ProduceEntry37 point e :=
  ⟨SetupDir37X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw, h.main⟩

public theorem InsideEntry37.kept (h : InsideEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : InsideEntry37 point e := by
  obtain ⟨L, p, h⟩ := h
  exact ⟨L, p, insideEntry37_kept h hw hi⟩

public theorem AllPairsEntry37.kept (h : AllPairsEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : AllPairsEntry37 point e :=
  ⟨h.pos, SetupDir37X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw,
    h.early⟩

public theorem BfsEntry37.kept (h : BfsEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : BfsEntry37 point e := by
  obtain ⟨mask, k, h⟩ := h
  exact ⟨mask, k, h.depthFits, h.maskLe, Dir74.kept h.dir hw, InputAt.kept h.input hw hi,
    BfsReady74.kept h.ready hw, hw _ _ h.depth, fun u ↦ hw _ _ (h.marks u)⟩

public theorem RowEntry37.kept (h : RowEntry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : RowEntry37 point e := by
  obtain ⟨L, c, P, r, k, lo, hi', nbr, h⟩ := h
  exact ⟨L, c, P, r, k, lo, hi', nbr, Static74.kept h.st hw hi, BfsReady74.kept h.ready hw,
    h.rowsLo, h.rowsFit, h.hk, h.loFit, h.hiFit, hw _ _ h.wpCell, hw _ _ h.kCell, hw _ _ h.nbrCell,
    hw _ _ h.loCell, hw _ _ h.hiCell, hw _ _ h.cxCell, hw _ _ h.rcCell⟩

public theorem Q5Entry37.kept (h : Q5Entry37 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : Q5Entry37 point e := by
  obtain ⟨L, i, p, ord, prev, rowS, h⟩ := h
  exact ⟨L, i, p, ord, prev, rowS, h.npos, h.hi, h.hp, Static74.kept h.st hw hi,
    RowList74.kept h.src hw, h.canon, h.stored, PieceScratch74.kept h.scratch hw, hw _ _ h.c178,
    hw _ _ h.c182, hw _ _ h.c175⟩

end entries

section units

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry37.erase {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ) :
    BaselineEntry37 point u.stmt (eraseU37 u σ) := by
  have hw : WordsKept σ.memory (eraseU37 u σ).memory := Store.wordsKept_eraseTo _ σ
  have hi : InputKept (u.inputBase n) n σ.memory (eraseU37 u σ).memory :=
    inputKept_eraseTo _ n σ
  cases u with
  | setup => exact .setup (SetupEntry.kept (BaselineEntry37.setup_inv h) hw hi)
  | keys => exact .keys (KeysEntry37.kept (BaselineEntry37.keys_inv h) hw hi)
  | produce => exact .produce (ProduceEntry37.kept (BaselineEntry37.produce_inv h) hw hi)
  | inside => exact .inside (InsideEntry37.kept (BaselineEntry37.inside_inv h) hw hi)
  | pairs => exact .pairs (AllPairsEntry37.kept (BaselineEntry37.pairs_inv h) hw hi)
  | bfs => exact .bfs (BfsEntry37.kept (BaselineEntry37.bfs_inv h) hw hi)
  | row => exact .row (RowEntry37.kept (BaselineEntry37.row_inv h) hw hi)
  | q5 => exact .q5 (Q5Entry37.kept (BaselineEntry37.q5_inv h) hw hi)

public theorem BaselineEntry37.inputAt {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ) :
    InputAt σ.memory (u.inputBase n) (u.inputPoint point) := by
  cases u with
  | setup => exact BaselineEntry37.setup_inv h
  | keys => exact (BaselineEntry37.keys_inv h).input
  | produce => exact (BaselineEntry37.produce_inv h).input
  | inside =>
    obtain ⟨_, _, e⟩ := BaselineEntry37.inside_inv h
    exact insideEntry37_inputAt e
  | pairs => exact (BaselineEntry37.pairs_inv h).input
  | bfs =>
    obtain ⟨_, _, e⟩ := BaselineEntry37.bfs_inv h
    exact e.input
  | row =>
    obtain ⟨L, _, _, _, _, _, _, _, e⟩ := BaselineEntry37.row_inv h
    have := e.st.input
    rw [(main37Ctx_policy_check point L).2] at this
    exact this
  | q5 =>
    obtain ⟨L, _, _, _, _, _, e⟩ := BaselineEntry37.q5_inv h
    have := e.st.input
    rw [(main37Ctx_policy_check point L).2] at this
    exact this

public theorem BaselineEntry37.erase_reals {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ) :
    (eraseU37 u σ).Reals ⊆ {x | ∃ j, j < 2 * n ∧ x = inputCoord (u.inputPoint point) j} := by
  intro x hx
  rw [eraseU37, Store.reals_eraseTo] at hx
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := hx
  have := (h.inputAt).coords j hj
  rw [ha] at this
  exact ⟨j, hj, (Value.real.inj (Option.some.inj this))⟩

public theorem BaselineEntry37.setup_terminates
    (h : BaselineEntry37 point (setup74Program 128 128) σ) (tape : BitTape) (c : ℕ) :
    ∃ k σ', Exec tape (setup74Program 128 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := h.setup_spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry37.keys_terminates (h : BaselineEntry37 point (geomKeys74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (geomKeys74 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := h.keys_spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry37.produce_terminates (h : BaselineEntry37 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
      ∃ k σ', Exec tape produce74 σ c k (.normal σ' c) := by
  rcases h.produce_run tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ', -, run, -⟩
  · exact .inl ⟨k, run⟩
  · exact .inr ⟨k, σ', run⟩

public theorem BaselineEntry37.inside_terminates (h : BaselineEntry37 point smallInside74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape smallInside74 σ c k (.normal σ' c) := by
  obtain ⟨L, p, e⟩ := h.inside_inv
  exact insideEntry37_terminates e tape c

public theorem BaselineEntry37.pairs_terminates (h : BaselineEntry37 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) := by
  obtain ⟨k, run, -⟩ := h.pairs_returns tape c
  exact ⟨k, run⟩

public theorem BaselineEntry37.bfs_terminates (h : BaselineEntry37 point bfs74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape bfs74 σ c k (.normal σ' c) := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  obtain ⟨k', σ', run, -⟩ :=
    bfsEntryAt37_spec e (Section74Context.ofInput point 0 (p37Delta n)) rfl rfl tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry37.row_terminates
    (h : BaselineEntry37 point (rowReport bfs74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (rowReport bfs74 128) σ c k (.normal σ' c) := by
  obtain ⟨L, c', P, r, k, lo, hi, nbr, spec⟩ := h.row_spec
  obtain ⟨k', σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry37.q5_terminates (h : BaselineEntry37 point q5TypedPiece74 σ) :
    ∀ tape c, ∃ k σ', Exec tape q5TypedPiece74 σ c k (.normal σ' c) := by
  intro tape c
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  obtain ⟨L, i, p, ord, prev, rowS, spec⟩ := h.q5_spec rep Cpos.le C1pos lin (fun _ ↦ 0) 0
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry37.total {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ)
    (tape : BitTape) (c : ℕ) : ∃ k out, Exec tape u.stmt σ c k out := by
  cases u with
  | setup =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.setup_terminates h tape c
    exact ⟨k, _, run⟩
  | keys =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.keys_terminates h tape c
    exact ⟨k, _, run⟩
  | produce =>
    rcases BaselineEntry37.produce_terminates h tape c with ⟨k, run⟩ | ⟨k, σ', run⟩
    · exact ⟨k, _, run⟩
    · exact ⟨k, _, run⟩
  | inside =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.inside_terminates h tape c
    exact ⟨k, _, run⟩
  | pairs =>
    obtain ⟨k, run⟩ := BaselineEntry37.pairs_terminates h tape c
    exact ⟨k, _, run⟩
  | bfs =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.bfs_terminates h tape c
    exact ⟨k, _, run⟩
  | row =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.row_terminates h tape c
    exact ⟨k, _, run⟩
  | q5 =>
    obtain ⟨k, σ', run⟩ := BaselineEntry37.q5_terminates h tape c
    exact ⟨k, _, run⟩

public theorem BaselineEntry37.isolation_ext {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ)
    {σ' : Store (wordWidth 96 n)} (ext : (eraseU37 u σ).Sub σ') (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU37 u σ) c k out₀ ∧ Exec tape u.stmt σ' c k out ∧
      Outcome.Sim (eraseU37 u σ) σ' out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ' c k' out' → k' = k ∧ out' = out := by
  obtain ⟨k, out₀, run₀⟩ := h.erase.total tape c
  obtain ⟨out, run, sim⟩ := run₀.sim ext
  exact ⟨k, out₀, out, run₀, run, sim, fun k' out' run' ↦ by
    obtain ⟨e₁, e₂⟩ := run.deterministic run'
    exact ⟨e₁.symm, e₂.symm⟩⟩

public theorem BaselineEntry37.isolation {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU37 u σ) c k out₀ ∧ Exec tape u.stmt σ c k out ∧
      Outcome.Sim (eraseU37 u σ) σ out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ c k' out' → k' = k ∧ out' = out :=
  h.isolation_ext (eraseU37_sub u σ) tape c

public theorem BaselineEntry37.isolation_agree {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ)
    {σ₂ : Store (wordWidth 96 n)} (same : eraseU37 u σ = eraseU37 u σ₂) {tape : BitTape}
    {c k₁ k₂ : ℕ} {out₁ out₂ : Outcome (wordWidth 96 n)} (run₁ : Exec tape u.stmt σ c k₁ out₁)
    (run₂ : Exec tape u.stmt σ₂ c k₂ out₂) :
    k₁ = k₂ ∧ ∃ out₀, Outcome.Sim (eraseU37 u σ) σ out₀ out₁ ∧
      Outcome.Sim (eraseU37 u σ) σ₂ out₀ out₂ := by
  obtain ⟨k, out₀, out, run₀, -, sim, uniq⟩ := h.isolation_ext (eraseU37_sub u σ) tape c
  obtain ⟨k', out₀', out', run₀', -, sim', uniq'⟩ :=
    h.isolation_ext (σ' := σ₂) (by rw [same]; exact eraseU37_sub u σ₂) tape c
  obtain ⟨rfl, rfl⟩ := run₀.deterministic run₀'
  obtain ⟨rfl, rfl⟩ := uniq k₁ out₁ run₁
  obtain ⟨rfl, rfl⟩ := uniq' k₂ out₂ run₂
  exact ⟨rfl, out₀, sim, sim'⟩

public theorem BaselineEntry37.isolation_reals {u : NPUnit37} (h : BaselineEntry37 point u.stmt σ)
    {tape : BitTape} {c k c' : ℕ} {σ' : Store (wordWidth 96 n)}
    (run : Exec tape u.stmt σ c k (.normal σ' c')) :
    ∃ τ', Exec tape u.stmt (eraseU37 u σ) c k (.normal τ' c') ∧ τ'.Sub σ' ∧
      τ'.Reals ⊆ σ'.Reals ∧
      σ'.Reals ⊆ τ'.Reals ∪ {x | (∃ r, σ'.reg r = σ.reg r ∧ σ.reg r = some (.real x)) ∨
        ∃ a, a ∉ u.footprint n ∧ σ'.memory a = σ.memory a ∧ σ.memory a = some (.real x)} := by
  obtain ⟨k₀, out₀, out, run₀, -, sim, uniq⟩ := h.isolation tape c
  obtain ⟨rfl, rfl⟩ := uniq k _ run
  cases out₀ with
  | returned r => cases sim
  | normal τ' c₀ =>
    obtain ⟨σ'', e, sub, fr⟩ := sim
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    have r := Outcome.Sim.reals (τ := eraseU37 u σ) (σ := σ) (c := c') (c' := c') ⟨_, rfl, sub, fr⟩
    refine ⟨τ', run₀, sub, r.1, r.2.trans ?_⟩
    rintro x (hx | (⟨r, -, -, hs, hx⟩ | ⟨a, -, ha, hs, hx⟩))
    · exact .inl hx
    · exact .inr (.inl ⟨r, hs, hx⟩)
    · refine .inr (.inr ⟨a, fun mem ↦ ?_, hs, hx⟩)
      have := Store.eraseTo_real_iff.mpr ⟨mem, hx⟩
      rw [eraseU37] at ha
      rw [ha] at this
      cases this

public theorem BaselineEntry37.produce_isolation (h : BaselineEntry37 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k,
      Exec tape produce74 (eraseU37 .produce σ) c k
        (.returned (UDG.Spec.exactDiameter point)) ∧
      Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k τ' σ',
      Exec tape produce74 (eraseU37 .produce σ) c k (.normal τ' c) ∧
      Exec tape produce74 σ c k (.normal σ' c) ∧ τ'.Sub σ') := by
  have hu : BaselineEntry37 point (NPUnit37.produce).stmt σ := h
  obtain ⟨k, out₀, out, run₀, run, sim, -⟩ := hu.isolation tape c
  have he : BaselineEntry37 point produce74 (eraseU37 .produce σ) := hu.erase
  rcases he.produce_run tape c with ⟨disc, k₁, e₁, -⟩ | ⟨conn, k₁, τ', L, e₁, -⟩
  · obtain ⟨rfl, rfl⟩ := e₁.deterministic run₀
    refine .inl ⟨disc, k₁, e₁, ?_⟩
    have : out = .returned (UDG.Spec.exactDiameter point) := sim
    rw [← this]
    exact run
  · obtain ⟨rfl, rfl⟩ := e₁.deterministic run₀
    obtain ⟨σ', e, sub, -⟩ := sim
    rw [e] at run
    exact .inr ⟨conn, k₁, τ', σ', e₁, run, sub⟩

public theorem baselineEntry37_inside_iff :
    BaselineEntry37 point smallInside74 σ ↔ InsideCat37 point smallInside74 σ := by
  constructor
  · intro h
    obtain ⟨L, p, e⟩ := h.inside_inv
    exact .inside L p e
  · intro h
    obtain ⟨-, L, p, e⟩ := h.inv
    exact .inside ⟨L, p, e⟩

end units

#print axioms NPUnit37.stmt_mem
#print axioms eraseU37_sub
#print axioms eraseU37_eq_eraseU35
#print axioms NPUnit37.stmt_eq_toU35
#print axioms eraseU37_inside
#print axioms BaselineEntry37.exists_unit
#print axioms SetupDir37X.kept
#print axioms KeysEntry37.kept
#print axioms ProduceEntry37.kept
#print axioms InsideEntry37.kept
#print axioms AllPairsEntry37.kept
#print axioms BfsEntry37.kept
#print axioms RowEntry37.kept
#print axioms Q5Entry37.kept
#print axioms BaselineEntry37.erase
#print axioms BaselineEntry37.inputAt
#print axioms BaselineEntry37.erase_reals
#print axioms BaselineEntry37.setup_terminates
#print axioms BaselineEntry37.keys_terminates
#print axioms BaselineEntry37.produce_terminates
#print axioms BaselineEntry37.inside_terminates
#print axioms BaselineEntry37.pairs_terminates
#print axioms BaselineEntry37.bfs_terminates
#print axioms BaselineEntry37.row_terminates
#print axioms BaselineEntry37.q5_terminates
#print axioms BaselineEntry37.total
#print axioms BaselineEntry37.isolation_ext
#print axioms BaselineEntry37.isolation
#print axioms BaselineEntry37.isolation_agree
#print axioms BaselineEntry37.isolation_reals
#print axioms BaselineEntry37.produce_isolation
#print axioms baselineEntry37_inside_iff

end UDG.Ram
