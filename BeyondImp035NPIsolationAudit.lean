module

public import BeyondImp035NPCatalogueAudit
public import BeyondImp033NPIsolationAudit

set_option autoImplicit false

namespace UDG.Ram

open BaselineAudit BeyondImp035Param BeyondImp035Partition

public inductive NPUnit35
  | setup
  | keys
  | produce
  | sm
  | pairs
  | bfs
  | row
  | q5

@[expose] public def NPUnit35.stmt : NPUnit35 → Stmt
  | .setup => setup74Program 128 128
  | .keys => geomKeys74 128
  | .produce => produce74
  | .sm => smPiece
  | .pairs => allPairs74 bfs74
  | .bfs => bfs74
  | .row => rowReport bfs74 128
  | .q5 => q5TypedPiece74

public theorem NPUnit35.stmt_mem (u : NPUnit35) : u.stmt ∈ baseUnits35 := by
  cases u <;> simp [NPUnit35.stmt, baseUnits35]

public theorem BaselineEntry35.exists_unit {n : ℕ} {point : Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry35 point st σ) :
    ∃ u : NPUnit35, st = u.stmt := by
  cases h
  exacts [⟨.setup, rfl⟩, ⟨.keys, rfl⟩, ⟨.produce, rfl⟩, ⟨.sm, rfl⟩, ⟨.pairs, rfl⟩, ⟨.bfs, rfl⟩,
    ⟨.row, rfl⟩, ⟨.q5, rfl⟩]

@[expose] public def NPUnit35.inputBase (n : ℕ) : NPUnit35 → ℕ
  | .setup => 0
  | _ => regionBase n .input

@[expose] public noncomputable def NPUnit35.inputPoint {n : ℕ} (point : Spec.Input n) :
    NPUnit35 → Spec.Input n
  | .setup => point
  | _ => fun i ↦ halfCoordinates (point i)

@[expose] public def NPUnit35.footprint (n : ℕ) (u : NPUnit35) : Set (BitVec (wordWidth 96 n)) :=
  inputCells (wordWidth 96 n) (u.inputBase n) n

@[expose] public noncomputable def eraseU35 {n : ℕ} (u : NPUnit35) (σ : Store (wordWidth 96 n)) :
    Store (wordWidth 96 n) :=
  σ.eraseTo (u.footprint n)

public theorem eraseU35_sub {n : ℕ} (u : NPUnit35) (σ : Store (wordWidth 96 n)) :
    (eraseU35 u σ).Sub σ :=
  Store.eraseTo_sub _ σ

section entries

variable {n : ℕ} {point : Spec.Input n} {m e : Mem (wordWidth 96 n)}

public theorem SetupDir35X.kept {w n : ℕ} {m e : Mem w} (h : SetupDir35X m n)
    (hw : WordsKept m e) : SetupDir35X e n :=
  ⟨⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩,
    Dir31Extra.kept h.extra hw⟩

public theorem KeysEntry35.kept (h : KeysEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : KeysEntry35 point e :=
  ⟨h.pos, SetupDir35X.kept h.setup hw, InputAt.kept h.input hw hi⟩

public theorem ProduceEntry35.kept (h : ProduceEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : ProduceEntry35 point e :=
  ⟨SetupDir35X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw, h.main⟩

public theorem SmEntry35.kept (h : SmEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : SmEntry35 point e := by
  obtain ⟨L, p, a, h⟩ := h
  exact ⟨L, p, a, Static74.kept h.st hw hi, h.small, hw _ _ h.c180, hw _ _ h.c177, hw _ _ h.c178,
    hw _ _ h.c179, hw _ _ h.c208, h.fits⟩

public theorem AllPairsEntry35.kept (h : AllPairsEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : AllPairsEntry35 point e :=
  ⟨h.pos, SetupDir35X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw,
    h.early⟩

public theorem BfsEntry35.kept (h : BfsEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : BfsEntry35 point e := by
  obtain ⟨mask, k, h⟩ := h
  exact ⟨mask, k, h.depthFits, h.maskLe, Dir74.kept h.dir hw, InputAt.kept h.input hw hi,
    BfsReady74.kept h.ready hw, hw _ _ h.depth, fun u ↦ hw _ _ (h.marks u)⟩

public theorem RowEntry35.kept (h : RowEntry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : RowEntry35 point e := by
  obtain ⟨L, c, P, r, k, lo, hi', nbr, h⟩ := h
  exact ⟨L, c, P, r, k, lo, hi', nbr, Static74.kept h.st hw hi, BfsReady74.kept h.ready hw,
    h.rowsLo, h.rowsFit, h.hk, h.loFit, h.hiFit, hw _ _ h.wpCell, hw _ _ h.kCell, hw _ _ h.nbrCell,
    hw _ _ h.loCell, hw _ _ h.hiCell, hw _ _ h.cxCell, hw _ _ h.rcCell⟩

public theorem Q5Entry35.kept (h : Q5Entry35 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : Q5Entry35 point e := by
  obtain ⟨L, i, p, ord, prev, rowS, h⟩ := h
  exact ⟨L, i, p, ord, prev, rowS, h.npos, h.hi, h.hp, Static74.kept h.st hw hi,
    RowList74.kept h.src hw, h.canon, h.stored, PieceScratch74.kept h.scratch hw, hw _ _ h.c178,
    hw _ _ h.c182, hw _ _ h.c175⟩

end entries

section units

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

public theorem BaselineEntry35.erase {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ) :
    BaselineEntry35 point u.stmt (eraseU35 u σ) := by
  have hw : WordsKept σ.memory (eraseU35 u σ).memory := Store.wordsKept_eraseTo _ σ
  have hi : InputKept (u.inputBase n) n σ.memory (eraseU35 u σ).memory :=
    inputKept_eraseTo _ n σ
  cases u with
  | setup => exact .setup (SetupEntry.kept (BaselineEntry35.setup_inv h) hw hi)
  | keys => exact .keys (KeysEntry35.kept (BaselineEntry35.keys_inv h) hw hi)
  | produce => exact .produce (ProduceEntry35.kept (BaselineEntry35.produce_inv h) hw hi)
  | sm => exact .sm (SmEntry35.kept (BaselineEntry35.sm_inv h) hw hi)
  | pairs => exact .pairs (AllPairsEntry35.kept (BaselineEntry35.pairs_inv h) hw hi)
  | bfs => exact .bfs (BfsEntry35.kept (BaselineEntry35.bfs_inv h) hw hi)
  | row => exact .row (RowEntry35.kept (BaselineEntry35.row_inv h) hw hi)
  | q5 => exact .q5 (Q5Entry35.kept (BaselineEntry35.q5_inv h) hw hi)

public theorem BaselineEntry35.inputAt {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ) :
    InputAt σ.memory (u.inputBase n) (u.inputPoint point) := by
  cases u with
  | setup => exact BaselineEntry35.setup_inv h
  | keys => exact (BaselineEntry35.keys_inv h).input
  | produce => exact (BaselineEntry35.produce_inv h).input
  | sm =>
    obtain ⟨L, _, _, e⟩ := BaselineEntry35.sm_inv h
    have := e.st.input
    rw [(main35Ctx_policy_check point L).2] at this
    exact this
  | pairs => exact (BaselineEntry35.pairs_inv h).input
  | bfs =>
    obtain ⟨_, _, e⟩ := BaselineEntry35.bfs_inv h
    exact e.input
  | row =>
    obtain ⟨L, _, _, _, _, _, _, _, e⟩ := BaselineEntry35.row_inv h
    have := e.st.input
    rw [(main35Ctx_policy_check point L).2] at this
    exact this
  | q5 =>
    obtain ⟨L, _, _, _, _, _, e⟩ := BaselineEntry35.q5_inv h
    have := e.st.input
    rw [(main35Ctx_policy_check point L).2] at this
    exact this

public theorem BaselineEntry35.erase_reals {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ) :
    (eraseU35 u σ).Reals ⊆ {x | ∃ j, j < 2 * n ∧ x = inputCoord (u.inputPoint point) j} := by
  intro x hx
  rw [eraseU35, Store.reals_eraseTo] at hx
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := hx
  have := (h.inputAt).coords j hj
  rw [ha] at this
  exact ⟨j, hj, (Value.real.inj (Option.some.inj this))⟩

public theorem BaselineEntry35.setup_terminates
    (h : BaselineEntry35 point (setup74Program 128 128) σ) (tape : BitTape) (c : ℕ) :
    ∃ k σ', Exec tape (setup74Program 128 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := h.setup_spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry35.keys_terminates (h : BaselineEntry35 point (geomKeys74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (geomKeys74 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := h.keys_spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry35.produce_terminates (h : BaselineEntry35 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
      ∃ k σ', Exec tape produce74 σ c k (.normal σ' c) := by
  rcases h.produce_run tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ', -, run, -⟩
  · exact .inl ⟨k, run⟩
  · exact .inr ⟨k, σ', run⟩

public theorem BaselineEntry35.sm_terminates (h : BaselineEntry35 point smPiece σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape smPiece σ c k (.normal σ' c) := by
  obtain ⟨L, p, a, spec⟩ := h.sm_spec
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry35.pairs_terminates (h : BaselineEntry35 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) := by
  obtain ⟨k, run, -⟩ := h.pairs_returns tape c
  exact ⟨k, run⟩

public theorem BaselineEntry35.bfs_terminates (h : BaselineEntry35 point bfs74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape bfs74 σ c k (.normal σ' c) := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  obtain ⟨k', σ', run, -⟩ :=
    bfsEntryAt35_spec e (Section74Context.ofInput point 0 (p35Delta n)) rfl rfl tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry35.row_terminates
    (h : BaselineEntry35 point (rowReport bfs74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (rowReport bfs74 128) σ c k (.normal σ' c) := by
  obtain ⟨L, c', P, r, k, lo, hi, nbr, spec⟩ := h.row_spec
  obtain ⟨k', σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k', σ', run⟩

public theorem BaselineEntry35.q5_terminates (h : BaselineEntry35 point q5TypedPiece74 σ) :
    ∀ tape c, ∃ k σ', Exec tape q5TypedPiece74 σ c k (.normal σ' c) := by
  intro tape c
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  obtain ⟨L, i, p, ord, prev, rowS, spec⟩ := h.q5_spec rep Cpos.le C1pos lin (fun _ ↦ 0) 0
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem BaselineEntry35.total {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ)
    (tape : BitTape) (c : ℕ) : ∃ k out, Exec tape u.stmt σ c k out := by
  cases u with
  | setup =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.setup_terminates h tape c
    exact ⟨k, _, run⟩
  | keys =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.keys_terminates h tape c
    exact ⟨k, _, run⟩
  | produce =>
    rcases BaselineEntry35.produce_terminates h tape c with ⟨k, run⟩ | ⟨k, σ', run⟩
    · exact ⟨k, _, run⟩
    · exact ⟨k, _, run⟩
  | sm =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.sm_terminates h tape c
    exact ⟨k, _, run⟩
  | pairs =>
    obtain ⟨k, run⟩ := BaselineEntry35.pairs_terminates h tape c
    exact ⟨k, _, run⟩
  | bfs =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.bfs_terminates h tape c
    exact ⟨k, _, run⟩
  | row =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.row_terminates h tape c
    exact ⟨k, _, run⟩
  | q5 =>
    obtain ⟨k, σ', run⟩ := BaselineEntry35.q5_terminates h tape c
    exact ⟨k, _, run⟩

public theorem BaselineEntry35.isolation_ext {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ)
    {σ' : Store (wordWidth 96 n)} (ext : (eraseU35 u σ).Sub σ') (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU35 u σ) c k out₀ ∧ Exec tape u.stmt σ' c k out ∧
      Outcome.Sim (eraseU35 u σ) σ' out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ' c k' out' → k' = k ∧ out' = out := by
  obtain ⟨k, out₀, run₀⟩ := h.erase.total tape c
  obtain ⟨out, run, sim⟩ := run₀.sim ext
  exact ⟨k, out₀, out, run₀, run, sim, fun k' out' run' ↦ by
    obtain ⟨e₁, e₂⟩ := run.deterministic run'
    exact ⟨e₁.symm, e₂.symm⟩⟩

public theorem BaselineEntry35.isolation {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU35 u σ) c k out₀ ∧ Exec tape u.stmt σ c k out ∧
      Outcome.Sim (eraseU35 u σ) σ out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ c k' out' → k' = k ∧ out' = out :=
  h.isolation_ext (eraseU35_sub u σ) tape c

public theorem BaselineEntry35.isolation_agree {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ)
    {σ₂ : Store (wordWidth 96 n)} (same : eraseU35 u σ = eraseU35 u σ₂) {tape : BitTape}
    {c k₁ k₂ : ℕ} {out₁ out₂ : Outcome (wordWidth 96 n)} (run₁ : Exec tape u.stmt σ c k₁ out₁)
    (run₂ : Exec tape u.stmt σ₂ c k₂ out₂) :
    k₁ = k₂ ∧ ∃ out₀, Outcome.Sim (eraseU35 u σ) σ out₀ out₁ ∧
      Outcome.Sim (eraseU35 u σ) σ₂ out₀ out₂ := by
  obtain ⟨k, out₀, out, run₀, -, sim, uniq⟩ := h.isolation_ext (eraseU35_sub u σ) tape c
  obtain ⟨k', out₀', out', run₀', -, sim', uniq'⟩ :=
    h.isolation_ext (σ' := σ₂) (by rw [same]; exact eraseU35_sub u σ₂) tape c
  obtain ⟨rfl, rfl⟩ := run₀.deterministic run₀'
  obtain ⟨rfl, rfl⟩ := uniq k₁ out₁ run₁
  obtain ⟨rfl, rfl⟩ := uniq' k₂ out₂ run₂
  exact ⟨rfl, out₀, sim, sim'⟩

public theorem BaselineEntry35.isolation_reals {u : NPUnit35} (h : BaselineEntry35 point u.stmt σ)
    {tape : BitTape} {c k c' : ℕ} {σ' : Store (wordWidth 96 n)}
    (run : Exec tape u.stmt σ c k (.normal σ' c')) :
    ∃ τ', Exec tape u.stmt (eraseU35 u σ) c k (.normal τ' c') ∧ τ'.Sub σ' ∧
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
    have r := Outcome.Sim.reals (τ := eraseU35 u σ) (σ := σ) (c := c') (c' := c') ⟨_, rfl, sub, fr⟩
    refine ⟨τ', run₀, sub, r.1, r.2.trans ?_⟩
    rintro x (hx | (⟨r, -, -, hs, hx⟩ | ⟨a, -, ha, hs, hx⟩))
    · exact .inl hx
    · exact .inr (.inl ⟨r, hs, hx⟩)
    · refine .inr (.inr ⟨a, fun mem ↦ ?_, hs, hx⟩)
      have := Store.eraseTo_real_iff.mpr ⟨mem, hx⟩
      rw [eraseU35] at ha
      rw [ha] at this
      cases this

public theorem BaselineEntry35.produce_isolation (h : BaselineEntry35 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k,
      Exec tape produce74 (eraseU35 .produce σ) c k
        (.returned (UDG.Spec.exactDiameter point)) ∧
      Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k τ' σ',
      Exec tape produce74 (eraseU35 .produce σ) c k (.normal τ' c) ∧
      Exec tape produce74 σ c k (.normal σ' c) ∧ τ'.Sub σ') := by
  have hu : BaselineEntry35 point (NPUnit35.produce).stmt σ := h
  obtain ⟨k, out₀, out, run₀, run, sim, -⟩ := hu.isolation tape c
  have he : BaselineEntry35 point produce74 (eraseU35 .produce σ) := hu.erase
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

end units

#print axioms NPUnit35.stmt_mem
#print axioms BaselineEntry35.exists_unit
#print axioms eraseU35_sub
#print axioms SetupDir35X.kept
#print axioms KeysEntry35.kept
#print axioms ProduceEntry35.kept
#print axioms SmEntry35.kept
#print axioms AllPairsEntry35.kept
#print axioms BfsEntry35.kept
#print axioms RowEntry35.kept
#print axioms Q5Entry35.kept
#print axioms BaselineEntry35.erase
#print axioms BaselineEntry35.inputAt
#print axioms BaselineEntry35.erase_reals
#print axioms BaselineEntry35.setup_terminates
#print axioms BaselineEntry35.keys_terminates
#print axioms BaselineEntry35.produce_terminates
#print axioms BaselineEntry35.sm_terminates
#print axioms BaselineEntry35.pairs_terminates
#print axioms BaselineEntry35.bfs_terminates
#print axioms BaselineEntry35.row_terminates
#print axioms BaselineEntry35.q5_terminates
#print axioms BaselineEntry35.total
#print axioms BaselineEntry35.isolation_ext
#print axioms BaselineEntry35.isolation
#print axioms BaselineEntry35.isolation_agree
#print axioms BaselineEntry35.isolation_reals
#print axioms BaselineEntry35.produce_isolation

end UDG.Ram
