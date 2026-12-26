module

public import Cache74FoldAudit
public import BeyondBaseNPLiftAudit
public import BeyondBaseNPEnvelopeAudit
import all RealRam
import all LowerArcCrossingRamAudit
import all Cache74FoldAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPMergeSafe

open UDG.Ram BaseNPLift BaseNPEnvelope BaselineAudit Set

@[expose] public def noNewI : Instruction → Bool
  | .realConst .. | .realUnary .. | .wordToReal .. => false
  | .realBinary .add .. | .realBinary .sub .. | .realBinary .mul .. | .realBinary .div .. => false
  | _ => true

@[expose] public def noNewS : Stmt → Bool
  | .prim i => noNewI i
  | .ret _ | .retInf => true
  | .seq a b => noNewS a && noNewS b
  | .ite _ a b => noNewS a && noNewS b
  | .loop _ b => noNewS b

section Steps

variable {w : ℕ}

private theorem setReg_at (σ : Store w) (d : Register) (v : Value w) :
    setReg (σ.at 0) d v = (σ.writeRegisterValue d v).at 1 := by
  simp [setReg, Store.at, Store.writeRegisterValue]

public theorem store_of_at {σ τ : Store w} {p : ℕ} (h : σ.at p = τ.at p) : σ = τ :=
  congrArg MachineState.store h

private theorem regResult_next {σ σ' : Store w} {d : Register} {res : Option (Value w)}
    (h : registerResult (σ.at 0) d res = .next (σ'.at 1)) :
    ∃ v, res = some v ∧ σ' = σ.writeRegisterValue d v := by
  cases res with
  | none => simp [registerResult] at h
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simp only [registerResult, Action.next.injEq, setReg_at] at h
    exact (store_of_at h).symm

@[expose] public def Store.writeCell (σ : Store w) (p : BitVec w) (v : Value w) : Store w :=
  {σ with memory := fun i ↦ if i = p then some v else σ.memory i}

@[simp] public theorem wrv_reg (σ : Store w) (d r : Register) (v : Value w) :
    (σ.writeRegisterValue d v).reg r = if r = d then some v else σ.reg r := rfl

@[simp] public theorem wrv_mem (σ : Store w) (d : Register) (v : Value w) :
    (σ.writeRegisterValue d v).memory = σ.memory := rfl

public theorem wrv_same (σ : Store w) (d : Register) (v : Value w) :
    (σ.writeRegisterValue d v).reg d = some v := by simp

public theorem wrv_ne (σ : Store w) {d r : Register} (v : Value w) (h : r ≠ d) :
    (σ.writeRegisterValue d v).reg r = σ.reg r := by simp [h]

public theorem wc_mem_same (σ : Store w) (p : BitVec w) (v : Value w) :
    (Store.writeCell σ p v).memory p = some v := by simp [Store.writeCell]

public theorem wc_mem_ne (σ : Store w) {p q : BitVec w} (v : Value w) (h : q ≠ p) :
    (Store.writeCell σ p v).memory q = σ.memory q := by simp [Store.writeCell, h]

@[simp] public theorem wc_reg (σ : Store w) (p : BitVec w) (v : Value w) :
    (Store.writeCell σ p v).reg = σ.reg := rfl

@[simp] public theorem wc_mem (σ : Store w) (p q : BitVec w) (v : Value w) :
    (Store.writeCell σ p v).memory q = if q = p then some v else σ.memory q := rfl

public theorem fetch1 (i : Instruction) (σ : Store w) :
    (#[i] : Program)[(σ.at 0).pc]? = some i := rfl

public theorem inv_realBinary {op : RealBinaryOp} {d x y : Register} {σ σ' : Store w}
    (h : machineStep #[.realBinary op d x y] (σ.at 0) = .next (σ'.at 1)) :
    ∃ a b v, σ.reg x = some a ∧ σ.reg y = some b ∧ evalRealBinary op a b = some v ∧
      σ' = σ.writeRegisterValue d v := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next h
  rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
    simp [Store.at, hx, hy] at hv
  exact ⟨a, b, v, rfl, rfl, hv, rfl⟩

public theorem inv_realUnary {op : RealUnaryOp} {d s : Register} {σ σ' : Store w}
    (h : machineStep #[.realUnary op d s] (σ.at 0) = .next (σ'.at 1)) :
    ∃ a v, σ.reg s = some a ∧ evalRealUnary op a = some v ∧ σ' = σ.writeRegisterValue d v := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next h
  rcases hs : σ.reg s with _ | a <;> simp [Store.at, hs] at hv
  exact ⟨a, v, rfl, hv, rfl⟩

public theorem inv_realConst {d : Register} {q : ℚ} {σ σ' : Store w}
    (h : machineStep #[.realConst d q] (σ.at 0) = .next (σ'.at 1)) :
    σ' = σ.writeRegisterValue d (.real (q : ℝ)) := by
  unfold machineStep at h
  rw [fetch1] at h
  simp only [Action.next.injEq, setReg_at] at h
  exact (store_of_at h).symm

public theorem inv_wordConst {d : Register} {n : ℕ} {σ σ' : Store w}
    (h : machineStep #[.wordConst d n] (σ.at 0) = .next (σ'.at 1)) :
    n < 2 ^ w ∧ σ' = σ.writeRegisterValue d (.word (BitVec.ofNat w n)) := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  split at h
  · simp only [Action.next.injEq, setReg_at] at h
    exact ⟨by assumption, (store_of_at h).symm⟩
  · cases h

public theorem inv_wordBinary {op : WordBinaryOp} {d x y : Register} {σ σ' : Store w}
    (h : machineStep #[.wordBinary op d x y] (σ.at 0) = .next (σ'.at 1)) :
    ∃ u : BitVec w, σ' = σ.writeRegisterValue d (.word u) := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  obtain ⟨v, hv, rfl⟩ := regResult_next h
  rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
    simp [Store.at, hx, hy] at hv
  cases a <;> cases b <;> cases op <;>
    simp only [evalWordBinary, comparisonWord, Option.some.injEq, reduceCtorEq] at hv <;>
    first
      | exact ⟨_, by rw [← hv]⟩
      | (split at hv <;> first | exact ⟨_, by rw [← Option.some.inj hv]⟩ | cases hv)

public theorem inv_load {tag : CellTag} {d a : Register} {σ σ' : Store w}
    (h : machineStep #[.load tag d a] (σ.at 0) = .next (σ'.at 1)) :
    ∃ p v, σ.reg a = some (.word p) ∧ σ.memory p = some v ∧ σ' = σ.writeRegisterValue d v := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  split at h
  next p hp =>
    obtain ⟨v, hv, rfl⟩ := regResult_next h
    have hm : σ.memory p = some v := by
      rcases hma : σ.memory p with _ | u
      · simp [Store.at, hma] at hv
      · simp only [Store.at, hma, Option.filter_some] at hv
        split at hv
        · exact hv
        · cases hv
    exact ⟨p, v, hp, hm, rfl⟩
  next => cases h

public theorem inv_store {a s : Register} {σ σ' : Store w}
    (h : machineStep #[.store a s] (σ.at 0) = .next (σ'.at 1)) :
    ∃ p v, σ.reg a = some (.word p) ∧ σ.reg s = some v ∧ σ' = Store.writeCell σ p v := by
  unfold machineStep at h
  rw [fetch1] at h
  dsimp only at h
  split at h
  next p v hp hv =>
    refine ⟨p, v, hp, hv, ?_⟩
    simp only [Action.next.injEq] at h
    have := congrArg MachineState.store h
    obtain ⟨r', m'⟩ := σ'
    simp only [MachineState.store, Store.at, Store.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    subst h1 h2
    rfl
  next => cases h

public theorem step_not_read {i : Instruction} {σ : Store w}
    {resume : Bool → MachineState w} (hi : ∀ d, i ≠ .readBit d)
    (h : machineStep #[i] (σ.at 0) = .readBit resume) : False := by
  unfold machineStep at h
  rw [fetch1] at h
  cases i with
  | readBit d => exact hi d rfl
  | wordConst => dsimp only at h; split at h <;> cases h
  | realConst => cases h
  | wordBinary | wordNot | realBinary | realUnary | wordToReal | realToWord =>
    dsimp only at h; simp only [registerResult] at h; split at h <;> cases h
  | load =>
    dsimp only at h; split at h
    · simp only [registerResult] at h; split at h <;> cases h
    · cases h
  | store => dsimp only at h; split at h <;> cases h
  | jump => cases h
  | branch => dsimp only at h; split at h <;> cases h
  | returnFinite => dsimp only at h; split at h <;> cases h
  | returnInfinity => cases h

public theorem exec_prim_step {tape : BitTape} {i : Instruction} {σ σ' : Store w}
    {c k c' : ℕ} (hi : ∀ d, i ≠ .readBit d) (run : Exec tape (.prim i) σ c k (.normal σ' c')) :
    machineStep #[i] (σ.at 0) = .next (σ'.at 1) := by
  cases run with
  | prim _ step => exact step
  | primRead _ step _ => exact (step_not_read hi step).elim

public theorem reals_wrv (σ : Store w) (d : Register) (v : Value w) :
    (σ.writeRegisterValue d v).Reals ⊆ σ.Reals ∪ {x | v = .real x} := by
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · simp only [wrv_reg] at hr
    split_ifs at hr
    · exact .inr (Option.some.inj hr)
    · exact .inl (.inl ⟨r, hr⟩)
  · exact .inl (.inr ⟨a, ha⟩)

public theorem reals_wrv_sub {σ : Store w} {d : Register} {v : Value w} {A : Set ℝ}
    (hv : ∀ x, v = .real x → x ∈ σ.Reals ∪ A) :
    (σ.writeRegisterValue d v).Reals ⊆ σ.Reals ∪ A := by
  intro x hx
  rcases reals_wrv σ d v hx with h | h
  · exact .inl h
  · exact hv x h

public theorem reals_wc_sub {σ : Store w} {p : BitVec w} {v : Value w} {A : Set ℝ}
    (hv : ∀ x, v = .real x → x ∈ σ.Reals ∪ A) :
    (Store.writeCell σ p v).Reals ⊆ σ.Reals ∪ A := by
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · exact .inl (.inl ⟨r, hr⟩)
  · simp only [wc_mem] at ha
    split_ifs at ha
    · exact hv x (Option.some.inj ha)
    · exact .inl (.inr ⟨a, ha⟩)

public theorem reals_noNew_step {i : Instruction} {σ σ' : Store w} (hi : noNewI i = true)
    (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) : σ'.Reals ⊆ σ.Reals := by
  by_cases inert : i.RealInert = true
  · exact reals_subset_of_inert_step inert step
  · cases i with
    | realBinary op d x y =>
      obtain ⟨a, b, v, -, -, hv, rfl⟩ := inv_realBinary step
      have hword : ∀ z, v ≠ .real z := by
        intro z hz
        subst hz
        cases a <;> cases b <;> cases op <;>
          simp_all [noNewI, evalRealBinary, comparisonWord]
      intro z hz
      rcases reals_wrv σ d v hz with h | h
      · exact h
      · exact (hword z h).elim
    | realToWord d s =>
      have h := step
      unfold machineStep at h
      rw [fetch1] at h
      dsimp only at h
      obtain ⟨v, hv, rfl⟩ := regResult_next h
      have hword : ∀ z, v ≠ .real z := by
        intro z hz
        subst hz
        rcases hs : σ.reg s with _ | a <;> simp [Store.at, hs] at hv
        cases a <;> simp [evalRealToWord] at hv
      intro z hz
      rcases reals_wrv σ d v hz with h | h
      · exact h
      · exact (hword z h).elim
    | _ => simp_all [noNewI, Instruction.RealInert]

end Steps

section Rules

variable {w : ℕ} {A : Set ℝ} {tape : BitTape}

public theorem SegmentGenerated.prim_gen {i : Instruction} {σ σ' : Store w} {c k c' : ℕ}
    (run : Exec tape (.prim i) σ c k (.normal σ' c')) (h : σ'.Reals ⊆ σ.Reals ∪ A) :
    SegmentGenerated A tape (.prim i) σ c k := by
  intro code b hc j s c'' hj seg
  have full : Steps (machineStep code) tape (σ.at b) c k (σ'.at (b + 1)) c' :=
    run.compile_correct code b hc
  have k1 : k = 1 := by cases run <;> rfl
  subst k1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · exact sg_start seg
  · obtain ⟨rfl, -⟩ := steps_det full seg
    exact h

public theorem GeneratesAt.prim_gen {i : Instruction} {σ : Store w}
    (h : ∀ tape c k σ' c', Exec tape (.prim i) σ c k (.normal σ' c') → σ'.Reals ⊆ σ.Reals ∪ A) :
    GeneratesAt A (.prim i) σ := by
  intro tape c k out run
  cases out with
  | normal σ' c' => exact SegmentGenerated.prim_gen run (h _ _ _ _ _ run)
  | returned r => cases run

public theorem GeneratesAt.of_noNew {st : Stmt} (h : noNewS st = true) (σ : Store w) :
    GeneratesAt A st σ := by
  induction st generalizing σ with
  | prim i =>
    refine GeneratesAt.prim_gen fun tape c k σ' c' run ↦ ?_
    cases run with
    | prim _ step => exact (reals_noNew_step h step).trans subset_union_left
    | primRead _ step resumed => exact (reals_subset_of_read_step step resumed).trans subset_union_left
  | ret src => exact .ret
  | retInf => exact .retInf
  | seq a d iha ihd =>
    simp only [noNewS, Bool.and_eq_true] at h
    exact GeneratesAt.seq (iha h.1 σ) fun _ _ _ σ₁ _ _ ↦ ihd h.2 σ₁
  | ite t x y ihx ihy =>
    simp only [noNewS, Bool.and_eq_true] at h
    exact GeneratesAt.ite (fun _ ↦ ihx h.1 σ) fun _ _ _ ↦ ihy h.2 σ
  | loop t body ih =>
    simp only [noNewS] at h
    exact GeneratesAt.loop (P := fun _ ↦ True) (fun τ _ _ _ _ ↦ ih h τ)
      (fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial) trivial

@[expose] public def GT (A : Set ℝ) (st : Stmt) (σ : Store w) (Q : Store w → Prop) : Prop :=
  GeneratesAt A st σ ∧ ∀ tape c k σ' c', Exec tape st σ c k (.normal σ' c') → Q σ'

@[expose] public def Next (A : Set ℝ) (i : Instruction) (σ : Store w) (K : Store w → Prop) :
    Prop :=
  ∀ tape c k σ₁ c₁, Exec tape (.prim i) σ c k (.normal σ₁ c₁) → σ₁.Reals ⊆ σ.Reals ∪ A ∧ K σ₁

public theorem GT.gen {st : Stmt} {σ : Store w} {Q : Store w → Prop} (h : GT A st σ Q) :
    GeneratesAt A st σ := h.1

public theorem GT.post {st : Stmt} {σ σ' : Store w} {Q : Store w → Prop} (h : GT A st σ Q)
    {c k c' : ℕ} (run : Exec tape st σ c k (.normal σ' c')) : Q σ' := h.2 _ _ _ _ _ run

public theorem GT.mono {st : Stmt} {σ : Store w} {Q Q' : Store w → Prop} (h : GT A st σ Q)
    (imp : ∀ σ', Q σ' → Q' σ') : GT A st σ Q' :=
  ⟨h.1, fun _ _ _ _ _ run ↦ imp _ (h.2 _ _ _ _ _ run)⟩

public theorem GT.cons {a d : Stmt} {σ : Store w} {Q : Store w → Prop}
    (h : GT A a σ fun σ₁ ↦ GT A d σ₁ Q) : GT A (.seq a d) σ Q := by
  refine ⟨GeneratesAt.seq h.1 fun tape c k σ₁ c₁ r ↦ (h.post r).1, ?_⟩
  intro tape c k σ' c' run
  cases run with
  | seqNormal r₁ r₂ => exact (h.post r₁).post r₂

public theorem GT.seq {a d : Stmt} {σ : Store w} {Q₁ Q : Store w → Prop} (ha : GT A a σ Q₁)
    (hd : ∀ σ₁, Q₁ σ₁ → GT A d σ₁ Q) : GT A (.seq a d) σ Q :=
  GT.cons (ha.mono hd)

public theorem GT.prim {i : Instruction} {σ : Store w} {K : Store w → Prop} (h : Next A i σ K) :
    GT A (.prim i) σ K :=
  ⟨GeneratesAt.prim_gen fun _ _ _ _ _ run ↦ (h _ _ _ _ _ run).1,
    fun _ _ _ _ _ run ↦ (h _ _ _ _ _ run).2⟩

public theorem GT.ite {t : Register} {x y : Stmt} {σ : Store w} {Q : Store w → Prop}
    (hx : σ.reg t = some (.word 0) → GT A x σ Q)
    (hy : ∀ v : BitVec w, σ.reg t = some (.word v) → v ≠ 0 → GT A y σ Q) :
    GT A (.ite t x y) σ Q := by
  refine ⟨GeneratesAt.ite (fun h ↦ (hx h).1) (fun v h nz ↦ (hy v h nz).1), ?_⟩
  intro tape c k σ' c' run
  cases run with
  | iteZeroNormal test r => exact (hx test).post r
  | iteNonzero test nz r => exact (hy _ test nz).post r

public theorem GT.loop {t : Register} {body : Stmt} {P : Store w → Prop}
    (hbody : ∀ τ (v : BitVec w), P τ → τ.reg t = some (.word v) → v ≠ 0 → GT A body τ P)
    {σ : Store w} (hσ : P σ) :
    GT A (.loop t body) σ fun τ ↦ P τ ∧ τ.reg t = some (.word 0) := by
  refine ⟨GeneratesAt.loop (P := P) (fun τ v hP ht nz ↦ (hbody τ v hP ht nz).1)
    (fun τ v _ _ _ τ' _ hP ht nz r ↦ (hbody τ v hP ht nz).post r) hσ, ?_⟩
  have key : ∀ {tp : BitTape} {st : Stmt} {σ0 : Store w} {c0 k0 : ℕ} {out : Outcome w},
      Exec tp st σ0 c0 k0 out → st = .loop t body → P σ0 → ∀ σ' c', out = .normal σ' c' →
        P σ' ∧ σ'.reg t = some (.word 0) := by
    intro tp st σ0 c0 k0 out run
    induction run with
    | loopExit test =>
      intro hst hP σ' c' hout
      cases hst
      cases hout
      exact ⟨hP, test⟩
    | loopNormal test nz rb _ _ ihl =>
      intro hst hP σ' c' hout
      cases hst
      exact ihl rfl ((hbody _ _ hP test nz).post rb) σ' c' hout
    | _ =>
      intro hst hP σ' c' hout
      first | (cases hout; done) | cases hst
  intro tape c k σ' c' run
  exact key run rfl hσ σ' c' rfl

public theorem GT.of_noNew {st : Stmt} {σ : Store w} {Q : Store w → Prop} (h : noNewS st = true)
    (post : ∀ tape c k σ' c', Exec tape st σ c k (.normal σ' c') → Q σ') : GT A st σ Q :=
  ⟨GeneratesAt.of_noNew h σ, post⟩

public theorem GT.of_memSpec {st : Stmt} {σ : Store w} {P : ℕ → Mem w → Prop}
    (h : noNewS st = true) (spec : MemSpec st σ.memory P) :
    GT A st σ fun σ' ↦ ∃ k, P k σ'.memory := by
  refine GT.of_noNew h fun tape c k σ' c' run ↦ ?_
  obtain ⟨k', out, run', post⟩ := spec tape c σ rfl
  obtain ⟨rfl, e⟩ := run'.deterministic run
  cases e
  exact ⟨_, post⟩

public theorem MemSpec.reached {st : Stmt} {σ σ' : Store w} {P : ℕ → Mem w → Prop}
    (spec : MemSpec st σ.memory P) {c k c' : ℕ} (run : Exec tape st σ c k (.normal σ' c')) :
    P k σ'.memory := by
  obtain ⟨k', out, run', post⟩ := spec tape c σ rfl
  obtain ⟨rfl, e⟩ := run'.deterministic run
  cases e
  exact post

section Next

variable {σ : Store w} {K : Store w → Prop}

private theorem notRead_realBinary (op : RealBinaryOp) (d x y : Register) :
    ∀ r, Instruction.realBinary op d x y ≠ .readBit r := fun _ h ↦ by cases h

public theorem Next.binary {op : RealBinaryOp} {d x y : Register}
    (h : ∀ a b v, σ.reg x = some a → σ.reg y = some b → evalRealBinary op a b = some v →
      (∀ z, v = .real z → z ∈ A) ∧ K (σ.writeRegisterValue d v)) :
    Next A (.realBinary op d x y) σ K := by
  intro tape c k σ₁ c₁ run
  obtain ⟨a, b, v, ha, hb, hv, rfl⟩ := inv_realBinary (exec_prim_step (fun _ h ↦ by cases h) run)
  obtain ⟨gen, cont⟩ := h a b v ha hb hv
  exact ⟨reals_wrv_sub fun z hz ↦ .inr (gen z hz), cont⟩

public theorem Next.arith {op : RealBinaryOp} {d x y : Register} {a b : ℝ}
    (hx : σ.reg x = some (.real a)) (hy : σ.reg y = some (.real b))
    (h : ∀ z, evalRealBinary (w := w) op (.real a) (.real b) = some (.real z) →
      z ∈ A ∧ K (σ.writeRegisterValue d (.real z)))
    (word : ∀ u, evalRealBinary (w := w) op (.real a) (.real b) = some (.word u) →
      K (σ.writeRegisterValue d (.word u))) :
    Next A (.realBinary op d x y) σ K := by
  refine Next.binary fun a' b' v ha hb hv ↦ ?_
  rw [hx] at ha
  rw [hy] at hb
  cases ha
  cases hb
  cases v with
  | real z =>
    obtain ⟨m, k⟩ := h z hv
    exact ⟨(fun z' e ↦ by cases e; exact m), k⟩
  | word u => exact ⟨(fun z' e ↦ by cases e), word u hv⟩

public theorem Next.sub {d x y : Register} {a b : ℝ} (hx : σ.reg x = some (.real a))
    (hy : σ.reg y = some (.real b)) (m : a - b ∈ A)
    (k : K (σ.writeRegisterValue d (.real (a - b)))) : Next A (.realBinary .sub d x y) σ K :=
  Next.arith hx hy (by
      intro z hz
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at hz
      subst hz
      exact ⟨m, k⟩)
    (by
      intro u hu
      simp [evalRealBinary] at hu)

public theorem Next.add {d x y : Register} {a b : ℝ} (hx : σ.reg x = some (.real a))
    (hy : σ.reg y = some (.real b)) (m : a + b ∈ A)
    (k : K (σ.writeRegisterValue d (.real (a + b)))) : Next A (.realBinary .add d x y) σ K :=
  Next.arith hx hy (by
      intro z hz
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at hz
      subst hz
      exact ⟨m, k⟩)
    (by
      intro u hu
      simp [evalRealBinary] at hu)

public theorem Next.mul {d x y : Register} {a b : ℝ} (hx : σ.reg x = some (.real a))
    (hy : σ.reg y = some (.real b)) (m : a * b ∈ A)
    (k : K (σ.writeRegisterValue d (.real (a * b)))) : Next A (.realBinary .mul d x y) σ K :=
  Next.arith hx hy (by
      intro z hz
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at hz
      subst hz
      exact ⟨m, k⟩)
    (by
      intro u hu
      simp [evalRealBinary] at hu)

public theorem Next.div {d x y : Register} {a b : ℝ} (hx : σ.reg x = some (.real a))
    (hy : σ.reg y = some (.real b))
    (k : b ≠ 0 → a / b ∈ A ∧ K (σ.writeRegisterValue d (.real (a / b)))) :
    Next A (.realBinary .div d x y) σ K :=
  Next.arith hx hy (fun z hz ↦ by
      simp only [evalRealBinary] at hz
      split_ifs at hz with hb
      simp only [Option.some.injEq, Value.real.injEq] at hz
      subst hz
      exact k hb)
    (by
      intro u hu
      simp only [evalRealBinary] at hu
      split_ifs at hu
      simp at hu)

public theorem Next.cmp {op : RealBinaryOp} {d x y : Register} (hop : noNewI (.realBinary op d x y) = true)
    (k : ∀ u : BitVec w, K (σ.writeRegisterValue d (.word u))) :
    Next A (.realBinary op d x y) σ K := by
  refine Next.binary fun a b v _ _ hv ↦ ?_
  cases a <;> cases b <;> cases op <;> simp_all [noNewI, evalRealBinary, comparisonWord] <;>
    (subst hv; exact ⟨(fun z e ↦ by cases e), k _⟩)

public theorem Next.sqrt {d s : Register} {a : ℝ} (hs : σ.reg s = some (.real a))
    (k : 0 ≤ a → Real.sqrt a ∈ A ∧ K (σ.writeRegisterValue d (.real (Real.sqrt a)))) :
    Next A (.realUnary .sqrt d s) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨a', v, ha, hv, rfl⟩ := inv_realUnary (exec_prim_step (fun _ h ↦ by cases h) run)
  rw [hs] at ha
  cases ha
  simp only [evalRealUnary] at hv
  split_ifs at hv with h0
  cases hv
  obtain ⟨m, cont⟩ := k h0
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e; exact .inr m), cont⟩

public theorem Next.realConst {d : Register} {q : ℚ} (m : ((q : ℚ) : ℝ) ∈ A)
    (k : K (σ.writeRegisterValue d (.real (q : ℝ)))) : Next A (.realConst d q) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain rfl := inv_realConst (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e; exact .inr m), k⟩

public theorem Next.wordConst {d : Register} {n : ℕ}
    (k : n < 2 ^ w → K (σ.writeRegisterValue d (.word (BitVec.ofNat w n)))) :
    Next A (.wordConst d n) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨fits, rfl⟩ := inv_wordConst (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e), k fits⟩

public theorem Next.wordBinary {op : WordBinaryOp} {d x y : Register}
    (k : ∀ u : BitVec w, K (σ.writeRegisterValue d (.word u))) :
    Next A (.wordBinary op d x y) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨u, rfl⟩ := inv_wordBinary (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by cases e), k u⟩

public theorem Next.load {tag : CellTag} {d a : Register}
    (k : ∀ p v, σ.reg a = some (.word p) → σ.memory p = some v → K (σ.writeRegisterValue d v)) :
    Next A (.load tag d a) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨p, v, hp, hm, rfl⟩ := inv_load (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wrv_sub (fun z e ↦ by subst e; exact .inl (.inr ⟨p, hm⟩)), k p v hp hm⟩

public theorem Next.loadR {tag : CellTag} {d a : Register} {p : BitVec w} {x : ℝ}
    (ha : σ.reg a = some (.word p)) (hm : σ.memory p = some (.real x))
    (k : K (σ.writeRegisterValue d (.real x))) : Next A (.load tag d a) σ K :=
  Next.load fun p' v hp hv ↦ by
    rw [ha] at hp
    cases hp
    rw [hm] at hv
    cases hv
    exact k

public theorem Next.store {a s : Register}
    (k : ∀ p v, σ.reg a = some (.word p) → σ.reg s = some v → K (Store.writeCell σ p v)) :
    Next A (.store a s) σ K := by
  intro tape c kk σ₁ c₁ run
  obtain ⟨p, v, hp, hv, rfl⟩ := inv_store (exec_prim_step (fun _ h ↦ by cases h) run)
  exact ⟨reals_wc_sub (fun z e ↦ by subst e; exact .inl (.inl ⟨s, hv⟩)), k p v hp hv⟩

public theorem Next.storeK {a s : Register} {p : BitVec w} {v : Value w}
    (ha : σ.reg a = some (.word p)) (hs : σ.reg s = some v)
    (k : K (Store.writeCell σ p v)) : Next A (.store a s) σ K :=
  Next.store fun p' v' hp hv ↦ by
    rw [ha] at hp
    cases hp
    rw [hs] at hv
    cases hv
    exact k

end Next

end Rules

section Depth

variable {L : Set ℝ} {x y : ℝ}

public theorem adm_leaf {m n : ℕ} (h : x ∈ Adm L m) (hmn : m ≤ n) : x ∈ Adm L n :=
  Adm.mono L hmn h

private theorem adm_pred {n : ℕ} (hn : 1 ≤ n) : n = (n - 1) + 1 := by omega

public theorem adm_add' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) (hy : y ∈ Adm L (n - 1)) :
    x + y ∈ Adm L n := by
  rw [adm_pred hn]; exact Adm.add_mem hx hy

public theorem adm_sub' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) (hy : y ∈ Adm L (n - 1)) :
    x - y ∈ Adm L n := by
  rw [adm_pred hn]; exact Adm.sub_mem hx hy

public theorem adm_mul' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) (hy : y ∈ Adm L (n - 1)) :
    x * y ∈ Adm L n := by
  rw [adm_pred hn]; exact Adm.mul_mem hx hy

public theorem adm_div' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) (hy : y ∈ Adm L (n - 1)) :
    x / y ∈ Adm L n := by
  rw [adm_pred hn]; exact Adm.div_mem hx hy

public theorem adm_sqrt' {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ Adm L (n - 1)) :
    Real.sqrt x ∈ Adm L n := by
  rw [adm_pred hn]; exact Adm.sqrt_mem hx

public theorem const_adm {d : ℕ} (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) :
    (((0 : ℚ) : ℝ) ∈ Adm L (d + 1)) ∧ (((2 : ℚ) : ℝ) ∈ Adm L d) ∧ (((4 : ℚ) : ℝ) ∈ Adm L d) ∧
      ((((1 : ℚ) / 2 : ℚ) : ℝ) ∈ Adm L (d + 1)) := by
  refine ⟨?_, by norm_num; exact two, by norm_num; exact four, ?_⟩
  · have e : (((0 : ℚ) : ℝ)) = 2 - 2 := by norm_num
    rw [e]; exact Adm.sub_mem two two
  · have e : ((((1 : ℚ) / 2 : ℚ) : ℝ)) = 2 / 4 := by norm_num
    rw [e]; exact Adm.div_mem two four

end Depth

syntax "adm" : tactic
macro_rules
  | `(tactic| adm) => `(tactic| first
      | exact adm_leaf (by assumption) (by omega)
      | (refine adm_sub' (by omega) ?_ ?_ <;> adm)
      | (refine adm_add' (by omega) ?_ ?_ <;> adm)
      | (refine adm_mul' (by omega) ?_ ?_ <;> adm)
      | (refine adm_div' (by omega) ?_ ?_ <;> adm)
      | (refine adm_sqrt' (by omega) ?_; adm))

macro "rd" : tactic => `(tactic| (
  simp (disch := first | decide | exact reportWord_ne (by omega) (by omega) (by omega)) only
    [wrv_same, wrv_ne, wrv_mem, wc_reg, wc_mem_same, wc_mem_ne]
  all_goals first | rfl | assumption))

macro "gs" : tactic => `(tactic| first
  | refine GT.cons ?_
  | refine GT.prim (Next.sub (by rd) (by rd) (by adm) ?_)
  | refine GT.prim (Next.add (by rd) (by rd) (by adm) ?_)
  | refine GT.prim (Next.mul (by rd) (by rd) (by adm) ?_)
  | (refine GT.prim (Next.div (by rd) (by rd) ?_); intro _; refine ⟨by adm, ?_⟩)
  | (refine GT.prim (Next.sqrt (by rd) ?_); intro _; refine ⟨by adm, ?_⟩)
  | refine GT.prim (Next.realConst (by adm) ?_)
  | (refine GT.prim (Next.cmp rfl ?_); intro _)
  | (refine GT.prim (Next.wordConst ?_); intro _)
  | (refine GT.prim (Next.wordBinary ?_); intro _)
  | refine GT.prim (Next.loadR (by rd) (by rd) ?_)
  | (refine GT.prim (Next.load ?_); intro _ _ _ _)
  | refine GT.prim (Next.storeK (by rd) (by rd) ?_)
  | (refine GT.prim (Next.store ?_); intro _ _ _ _)
  | refine GT.ite (fun _ ↦ ?_) (fun _ _ _ ↦ ?_))

macro "gsn" : tactic => `(tactic| first
  | exact GT.of_noNew (by rfl) (fun _ _ _ _ _ _ ↦ trivial)
  | gs)

@[expose] public def mergeDepth (d e : ℕ) : ℕ := max e (d + 9) + 7

@[expose] public def RegIn {w : ℕ} (L : Set ℝ) (n : ℕ) (σ : Store w) (r : Register) : Prop :=
  ∃ x, σ.reg r = some (.real x) ∧ x ∈ Adm L n

@[expose] public def MemIn {w : ℕ} (L : Set ℝ) (n : ℕ) (σ : Store w) (a : ℕ) : Prop :=
  ∃ x, σ.memory (BitVec.ofNat w a) = some (.real x) ∧ x ∈ Adm L n

@[expose] public def SpanCells {w : ℕ} (L : Set ℝ) (d B W : ℕ) (σ : Store w) : Prop :=
  MemIn L B σ W ∧ MemIn L B σ (W + 1) ∧ MemIn L d σ (W + 2)

@[expose] public def SpanEntry {w : ℕ} (L : Set ℝ) (d B W : ℕ) (σ : Store w) : Prop :=
  RegIn L d σ 0 ∧ RegIn L d σ 1 ∧ RegIn L d σ 2 ∧ RegIn L d σ 3 ∧ RegIn L d σ 4 ∧
    SpanCells L d B W σ

@[expose] public def OrderedJoin {w : ℕ} (L : Set ℝ) (d B W : ℕ) (σ : Store w) : Prop :=
  RegIn L d σ 0 ∧ RegIn L (d + 3) σ 1 ∧ RegIn L (d + 3) σ 2 ∧ RegIn L (d + 3) σ 3 ∧
    RegIn L (d + 3) σ 4 ∧ SpanCells L d B W σ

@[expose] public def CrossJoin {w : ℕ} (L : Set ℝ) (d B W : ℕ) (σ : Store w) : Prop :=
  RegIn L (d + 3) σ 1 ∧ RegIn L (d + 3) σ 2 ∧ RegIn L (d + 3) σ 3 ∧ RegIn L (d + 3) σ 4 ∧
    SpanCells L d B W σ

@[expose] public def SavedJoin {w : ℕ} (L : Set ℝ) (d B W : ℕ) (σ : Store w) : Prop :=
  MemIn L (d + 3) σ (W + 11) ∧ MemIn L (d + 3) σ (W + 12) ∧ MemIn L (d + 3) σ (W + 13) ∧
    MemIn L (d + 3) σ (W + 14) ∧ SpanCells L d B W σ

macro "fin" : tactic => `(tactic| (
  try simp only [RegIn, MemIn, SpanCells, OrderedJoin, CrossJoin, SavedJoin]
  repeat' (first | exact ⟨_, by rd, by adm⟩ | apply And.intro)))

macro "opn" h:ident : tactic => `(tactic| (
  simp only [RegIn, MemIn, SpanCells, SpanEntry, OrderedJoin, CrossJoin, SavedJoin] at $h:ident
  casesm* ∃ _, _, _ ∧ _))

section Span

variable {w : ℕ} {L : Set ℝ} {d B W : ℕ}

public theorem orderLowerArcPair_gt {σ : Store w}
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hB : d + 9 ≤ B)
    (hσ : SpanEntry L d B W σ) :
    GT (Adm L (B + 7)) orderLowerArcPair σ (OrderedJoin L d B W) := by
  obtain ⟨c0, c2, c4, ch⟩ := const_adm two four
  opn hσ
  unfold orderLowerArcPair swapArcRealRegisters
  repeat' gs
  all_goals fin

@[expose] public def chainI : List Instruction → Stmt → Stmt
  | [], tail => tail
  | i :: rest, tail => .seq (.prim i) (chainI rest tail)

@[expose] public def crossingCode : Stmt :=
  chainI [.realBinary .lt 7 1 3]
    (.ite 7 (.prim (.wordConst 0 0))
      (.seq
        (chainI [.realBinary .sub 5 3 1, .realBinary .mul 5 5 5,
            .realBinary .sub 6 4 2, .realBinary .mul 6 6 6,
            .realBinary .add 5 5 6, .realConst 6 4, .realBinary .mul 7 6 0]
          (.prim (.realBinary .le 7 5 7)))
        (.ite 7 (.prim (.wordConst 0 0))
          (.seq
            (chainI [.realBinary .div 6 5 6, .realBinary .sub 6 0 6, .realBinary .div 6 6 5]
              (.prim (.realUnary .sqrt 5 6)))
            (.seq
              (chainI [.realConst 6 (1 / 2), .realBinary .sub 0 3 1, .realBinary .mul 0 0 5,
                  .realBinary .add 7 2 4, .realBinary .mul 7 7 6]
                (.prim (.realBinary .sub 7 7 0)))
              (chainI [.realBinary .le 0 7 2]
                (.ite 0 (.prim (.wordConst 0 0))
                  (chainI [.realBinary .le 0 7 4]
                    (.ite 0 (.prim (.wordConst 0 0))
                      (chainI [.realBinary .sub 0 4 2, .realBinary .mul 5 0 5,
                          .realBinary .add 0 1 3, .realBinary .mul 0 0 6, .realBinary .add 5 0 5]
                        (.prim (.wordConst 0 1))))))))))))

private theorem lowerArcCrossingRam_eq : lowerArcCrossingRam = crossingCode := by
  rfl

set_option maxHeartbeats 1000000 in
public theorem lowerArcCrossingRam_gt {σ : Store w}
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hB : d + 9 ≤ B)
    (hσ : OrderedJoin L d B W σ) :
    GT (Adm L (B + 7)) lowerArcCrossingRam σ (CrossJoin L d B W) := by
  obtain ⟨c0, c2, c4, ch⟩ := const_adm two four
  opn hσ
  rw [lowerArcCrossingRam_eq]
  simp only [crossingCode, chainI]
  repeat' gs
  all_goals fin

public theorem clipLowerArcCrossing_gt {σ : Store w} (fit : W + 16 < 2 ^ w)
    (hσ : CrossJoin L d B W σ) :
    GT (Adm L (B + 7)) (clipLowerArcCrossing W (W + 1)) σ (CrossJoin L d B W) := by
  opn hσ
  unfold clipLowerArcCrossing clipPresentLowerArcCrossing
  repeat' gs
  all_goals fin

public theorem saveLowerArcSpanCenters_gt {σ : Store w} (fit : W + 16 < 2 ^ w)
    (hσ : CrossJoin L d B W σ) :
    GT (Adm L (B + 7)) (saveLowerArcSpanCenters (W + 11)) σ (SavedJoin L d B W) := by
  opn hσ
  simp only [saveLowerArcSpanCenters, Nat.add_assoc, Nat.reduceAdd]
  repeat' gs
  all_goals fin

set_option maxHeartbeats 1000000 in

public theorem emitLowerArcUnsplit_gt {σ : Store w} (wantMin : Bool)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hB : d + 9 ≤ B)
    (fit : W + 16 < 2 ^ w) (hσ : SavedJoin L d B W σ) :
    GT (Adm L (B + 7))
      (emitLowerArcUnsplit wantMin (W + 2) W (W + 1) (W + 11) (W + 12) (W + 13) (W + 14)
        (W + 16) (W + 3) (W + 4)) σ fun _ ↦ True := by
  obtain ⟨c0, c2, c4, ch⟩ := const_adm two four
  opn hσ
  unfold emitLowerArcUnsplit chooseLowerArcAtSpanMidpoint loadLowerArcMidpointReal
    evaluateLowerArcAtSpanMidpoint computeLowerArcSpanMidpoint evaluateLowerArc
  repeat' gsn

public theorem mergeLowerArcSpanRam_gen {σ : Store w} (wantMin : Bool)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hB : d + 9 ≤ B)
    (fit : W + 16 < 2 ^ w) (hσ : SpanEntry L d B W σ) :
    GeneratesAt (Adm L (B + 7)) (mergeLowerArcSpanRam wantMin (envelopeSlots W).span) σ := by
  have split : ∀ (τ : Store w), GT (Adm L (B + 7))
      (emitLowerArcSplit (W + 15) (W + 1)
        (if wantMin then W + 11 else W + 11 + 2) (if wantMin then W + 11 + 1 else W + 11 + 3)
        (if wantMin then W + 11 + 2 else W + 11) (if wantMin then W + 11 + 3 else W + 11 + 1)
        (W + 3) (W + 4)) τ fun _ ↦ True := fun τ ↦
    GT.of_noNew (by cases wantMin <;> rfl) fun _ _ _ _ _ _ ↦ trivial
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold mergeLowerArcSpanRam prepareLowerArcSpanOutput findLowerArcSpanSplit
  simp only [envelopeSlots]
  refine GT.seq (Q₁ := SavedJoin L d B W) ?_ fun σ₃ h₃ ↦ GT.ite (fun _ ↦ ?_) fun _ _ _ ↦ split σ₃
  · refine GT.seq (Q₁ := CrossJoin L d B W) ?_ fun σ₂ h₂ ↦ saveLowerArcSpanCenters_gt fit h₂
    refine GT.seq (orderLowerArcPair_gt two four hB hσ) fun σ₁ h₁ ↦ ?_
    exact GT.seq (lowerArcCrossingRam_gt two four hB h₁) fun σ₂ h₂ ↦ clipLowerArcCrossing_gt fit h₂
  · simpa only [Nat.add_assoc, Nat.reduceAdd] using emitLowerArcUnsplit_gt wantMin two four hB fit h₃

end Span

section Scan

variable {w : ℕ} {tape : BitTape}

public theorem exec_det {st : Stmt} {σ σ₁ σ₂ : Store w} {c k k' c₁ c₂ : ℕ}
    (r₁ : Exec tape st σ c k (.normal σ₁ c₁)) (r₂ : Exec tape st σ c k' (.normal σ₂ c₂)) :
    σ₁ = σ₂ := by
  have := (r₁.deterministic r₂).2
  cases this
  rfl

public theorem min_adm {L : Set ℝ} {n : ℕ} {a b : ℝ} (ha : a ∈ Adm L n) (hb : b ∈ Adm L n) :
    min a b ∈ Adm L n := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

public theorem scanAdvance_sub (l r : ℝ × (ℝ × ℝ)) (ls rs : List (ℝ × (ℝ × ℝ))) :
    (∀ p ∈ (scanAdvance l r ls rs).1, p ∈ l :: ls) ∧ (∀ p ∈ (scanAdvance l r ls rs).2, p ∈ r :: rs) := by
  unfold scanAdvance
  split_ifs <;> simp (config := { contextual := true })

variable {L : Set ℝ} {d B : ℕ} {Lay : EnvelopeScanLayout} {wantMin : Bool}
  {R top : ℝ} {f g : ℝ → ℝ} {total : List (ℝ × (ℝ × ℝ))}

public theorem scanBody_gen {σ : Store w} {ls rs emitted : List (ℝ × (ℝ × ℝ))} {l r : ℝ × (ℝ × ℝ)}
    {prev : ℝ} {pL qL pR qR : ℕ} (space : EnvelopeScanSpace w Lay)
    (ready : EnvelopeScanReady Lay wantMin R top f g total (l :: ls) (r :: rs) prev emitted
      pL qL pR qR σ.memory)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hB : d + 9 ≤ B)
    (hR : R ∈ Adm L d) (hprev : prev ∈ Adm L B)
    (hl : l.1 ∈ Adm L B ∧ l.2.1 ∈ Adm L d ∧ l.2.2 ∈ Adm L d)
    (hr : r.1 ∈ Adm L B ∧ r.2.1 ∈ Adm L d ∧ r.2.2 ∈ Adm L d) :
    GeneratesAt (Adm L (B + 7)) (scanBody wantMin (envelopeSlots Lay.work)) σ := by
  obtain ⟨loC, radC, endC, cenC, leC, lcC, lnC, reC, rcC, rnC, lW, rW, oW, lIn, rIn, room, lV, rV,
    owed⟩ := ready
  rcases l with ⟨a, x1, y1⟩
  rcases r with ⟨b, x2, y2⟩
  obtain ⟨aCell, x1Cell, y1Cell, -⟩ := lW
  obtain ⟨bCell, x2Cell, y2Cell, -⟩ := rW
  simp only [List.length_cons] at lIn rIn
  obtain ⟨w1, w2, w3, w4⟩ := space.inputsAboveWork
  obtain ⟨o1, o2, o3, o4⟩ := space.inputsBelowOut
  have o5 := space.outOrdered
  have oCF := space.outCentersFit
  have three := space.wordFits
  have wf : Lay.work + 17 < 2 ^ w := by omega
  unfold scanBody
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨k1, s1, e1, -, m1⟩ := storeScanStop_exec (S := envelopeSlots Lay.work) (tape := tape)
    (cursor := c) (a := a) (b := b) (by omega) (show Lay.work + 5 < 2 ^ w by omega)
    (show Lay.work + 8 < 2 ^ w by omega) (show Lay.work + 1 < 2 ^ w by omega) leC reC aCell bCell
  obtain rfl := exec_det run₁ e1
  change σ₁.memory = cellUpdate σ.memory (Lay.work + 1) (.real (min a b)) at m1
  have read1 (s : ℕ) (sF : s < 2 ^ w) (ne : s ≠ Lay.work + 1) :
      σ₁.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [m1, cellUpdate_other _ _ sF (by omega) ne]
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ₁) fun tape c k σ₂ c₂ run₂ ↦ ?_
  obtain ⟨s2, e2, r20, r21, r22, r23, r24, m2⟩ := loadScanCenters_exec
    (S := envelopeSlots Lay.work) (tape := tape) (cursor := c) (by omega)
    (show Lay.work + 6 < 2 ^ w by omega) (show Lay.work + 9 < 2 ^ w by omega)
    (show Lay.work + 2 < 2 ^ w by omega)
    ((read1 (Lay.work + 6) (by omega) (by omega)).trans lcC)
    ((read1 (Lay.work + 9) (by omega) (by omega)).trans rcC)
    (by rw [read1 _ (by omega) (by omega)]; exact x1Cell)
    (by rw [read1 _ (by omega) (by omega)]; exact y1Cell)
    (by rw [read1 _ (by omega) (by omega)]; exact x2Cell)
    (by rw [read1 _ (by omega) (by omega)]; exact y2Cell)
    ((read1 (Lay.work + 2) (by omega) (by omega)).trans radC)
  obtain rfl := exec_det run₂ e2
  have entry : SpanEntry L d B Lay.work σ₂ := by
    refine ⟨⟨_, r20, hR⟩, ⟨_, r21, hl.2.1⟩, ⟨_, r22, hl.2.2⟩, ⟨_, r23, hr.2.1⟩, ⟨_, r24, hr.2.2⟩,
      ⟨prev, ?_, hprev⟩, ⟨min a b, ?_, min_adm hl.1 hr.1⟩, ⟨R, ?_, hR⟩⟩
    · rw [m2, read1 _ (by omega) (by omega)]; exact loC
    · rw [m2, m1, cellUpdate_same]
    · rw [m2, read1 _ (by omega) (by omega)]; exact radC
  exact GeneratesAt.seq (mergeLowerArcSpanRam_gen wantMin two four hB (by omega) entry)
    fun _ _ _ σ₃ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₃

@[expose] public def ScanInv (L : Set ℝ) (S : Set (ℝ × ℝ)) (E : Set ℝ) (B : ℕ)
    (Lay : EnvelopeScanLayout) (wantMin : Bool) (R top : ℝ) (f g : ℝ → ℝ)
    (total : List (ℝ × (ℝ × ℝ))) (τ : Store w) : Prop :=
  ∃ (ls rs : List (ℝ × (ℝ × ℝ))) (prev : ℝ) (emitted : List (ℝ × (ℝ × ℝ))) (pL qL pR qR : ℕ),
    EnvelopeScanReady Lay wantMin R top f g total ls rs prev emitted pL qL pR qR τ.memory ∧
    (∃ v : BitVec w, τ.reg 7 = some (.word v) ∧ (v = 0 ↔ ls = [] ∨ rs = [])) ∧
    GoodPieces S E R ls ∧ GoodPieces S E R rs ∧ prev ∈ Adm L B

variable {S : Set (ℝ × ℝ)} {E : Set ℝ} {e : ℕ}

public theorem scanLoop_gen {σ : Store w} (space : EnvelopeScanSpace w Lay)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d)
    (inv : ScanInv L S E (max e (d + 9)) Lay wantMin R top f g total σ) :
    GeneratesAt (Adm L (mergeDepth d e)) (.loop 7 (scanBody wantMin (envelopeSlots Lay.work))) σ := by
  refine GeneratesAt.loop (P := ScanInv L S E (max e (d + 9)) Lay wantMin R top f g total)
    ?_ ?_ inv
  · rintro τ v ⟨ls, rs, prev, emitted, pL, qL, pR, qR, ready, ⟨v', test', flag⟩, gl, gr, hp⟩ test nz
    rw [test] at test'
    cases test'
    have stop : ¬ (ls = [] ∨ rs = []) := fun h ↦ nz (flag.mpr h)
    obtain ⟨l, ls', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inl h))
    obtain ⟨r, rs', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inr h))
    have al := gl.adm hS hR hE two four l List.mem_cons_self
    have ar := gr.adm hS hR hE two four r List.mem_cons_self
    exact scanBody_gen space ready two four (le_max_right _ _) hR hp al ar
  · rintro τ v tape c k τ' c' ⟨ls, rs, prev, emitted, pL, qL, pR, qR, ready, ⟨v', test', flag⟩, gl, gr,
      hp⟩ test nz run
    rw [test] at test'
    cases test'
    have stop : ¬ (ls = [] ∨ rs = []) := fun h ↦ nz (flag.mpr h)
    obtain ⟨l, ls', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inl h))
    obtain ⟨r, rs', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inr h))
    obtain ⟨k1, mid, pL', qL', pR', qR', body, -, ready', flag', -⟩ :=
      scanBody_step (tape := tape) (cursor := c) space ready
    obtain rfl := exec_det run body
    have al := gl.adm hS hR hE two four l List.mem_cons_self
    have ar := gr.adm hS hR hE two four r List.mem_cons_self
    obtain ⟨sub1, sub2⟩ := scanAdvance_sub l r ls' rs'
    exact ⟨_, _, _, _, _, _, _, _, ready', flag', gl.of_subset sub1, gr.of_subset sub2,
      min_adm al.1 ar.1⟩

public theorem scanEnvelopeProgram_gen {σ : Store w} {lo : ℝ} {left right : List (ℝ × (ℝ × ℝ))}
    (space : EnvelopeScanSpace w Lay)
    (leftFit : left.length ≤ Lay.leftCap) (rightFit : right.length ≤ Lay.rightCap)
    (room : 2 * (left.length + right.length) ≤ Lay.outCap)
    (leftValid : arcEndListValid (representsLowerHeight R f) lo top left)
    (rightValid : arcEndListValid (representsLowerHeight R g) lo top right)
    (loCell : σ.memory (BitVec.ofNat w Lay.work) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (Lay.work + 2)) = some (.real R))
    (endCell : σ.memory (BitVec.ofNat w (Lay.work + 3)) =
      some (.word (BitVec.ofNat w Lay.outEnds)))
    (centerCell : σ.memory (BitVec.ofNat w (Lay.work + 4)) =
      some (.word (BitVec.ofNat w Lay.outCenters)))
    (leftEndCell : σ.memory (BitVec.ofNat w (Lay.work + 5)) =
      some (.word (BitVec.ofNat w Lay.leftEnds)))
    (leftCenterCell : σ.memory (BitVec.ofNat w (Lay.work + 6)) =
      some (.word (BitVec.ofNat w Lay.leftCenters)))
    (leftCountCell : σ.memory (BitVec.ofNat w (Lay.work + 7)) =
      some (.word (BitVec.ofNat w left.length)))
    (rightEndCell : σ.memory (BitVec.ofNat w (Lay.work + 8)) =
      some (.word (BitVec.ofNat w Lay.rightEnds)))
    (rightCenterCell : σ.memory (BitVec.ofNat w (Lay.work + 9)) =
      some (.word (BitVec.ofNat w Lay.rightCenters)))
    (rightCountCell : σ.memory (BitVec.ofNat w (Lay.work + 10)) =
      some (.word (BitVec.ofNat w right.length)))
    (leftWords : ArcRecordWords σ.memory Lay.leftEnds Lay.leftCenters left)
    (rightWords : ArcRecordWords σ.memory Lay.rightEnds Lay.rightCenters right)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodLeft : GoodPieces S E R left) (goodRight : GoodPieces S E R right) :
    GeneratesAt (Adm L (mergeDepth d e)) (scanEnvelopeProgram wantMin Lay) σ := by
  obtain ⟨w1, w2, w3, w4⟩ := space.inputsAboveWork
  obtain ⟨o1, o2, o3, o4⟩ := space.inputsBelowOut
  have o5 := space.outOrdered
  have oCF := space.outCentersFit
  have three := space.wordFits
  have eq : mergeLowerEnvelopeLists wantMin R lo left right =
      scanLowerEnvelopes wantMin R lo left right := mergeLowerEnvelopeLists_eq_scan _ _ _ _ _
  have ready : EnvelopeScanReady Lay wantMin R top f g (mergeLowerEnvelopeLists wantMin R lo left right)
      left right lo [] Lay.leftEnds Lay.leftCenters Lay.rightEnds Lay.rightCenters σ.memory :=
    ⟨loCell, radiusCell, by simpa using endCell, by simpa using centerCell, leftEndCell,
      leftCenterCell, leftCountCell, rightEndCell, rightCenterCell, rightCountCell, leftWords,
      rightWords, trivial, ⟨le_rfl, by omega, le_rfl, by omega⟩, ⟨le_rfl, by omega, le_rfl, by omega⟩,
      by simpa using room, leftValid, rightValid, by simpa using eq.symm⟩
  unfold scanEnvelopeProgram
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨s1, e1, m1, v, r7, flag⟩ := scanFlag_exec (S := envelopeSlots Lay.work) (tape := tape)
    (cursor := c) (nL := left.length) (nR := right.length) (by omega)
    (show Lay.work + 7 < 2 ^ w by omega) (show Lay.work + 10 < 2 ^ w by omega) (by omega)
    (by omega) leftCountCell rightCountCell
  obtain rfl := exec_det run₁ e1
  rw [← m1] at ready
  exact scanLoop_gen space hS hR hE two four ⟨left, right, lo, [], _, _, _, _, ready,
    ⟨v, r7, by simpa [List.length_eq_zero_iff] using flag⟩, goodLeft, goodRight,
    Adm.mono L (le_max_left _ _) hlo⟩

end Scan

section Pair

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem pairCoalescePhase_noNew (H W : ℕ) : noNewS (pairCoalescePhase H W) = true := by
  rfl

public theorem pairMovePhase_noNew (H W : ℕ) : noNewS (pairMovePhase H W) = true := by
  rfl

public theorem pairCoalescePhase_gen {A : Set ℝ} (H W : ℕ) (σ : Store w) :
    GeneratesAt A (pairCoalescePhase H W) σ :=
  GeneratesAt.of_noNew (pairCoalescePhase_noNew H W) σ

public theorem pairMovePhase_gen {A : Set ℝ} (H W : ℕ) (σ : Store w) :
    GeneratesAt A (pairMovePhase H W) σ :=
  GeneratesAt.of_noNew (pairMovePhase_noNew H W) σ

public theorem pairScanPhase_gen {H W aE aC bE bC se sc scrCap : ℕ} {wantMin : Bool}
    {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    (order : H + 18 ≤ W)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (scrOrdered : se + scrCap ≤ sc) (fits : sc + 2 * scrCap < 2 ^ w)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : σ.memory (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : σ.memory (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : σ.memory (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : σ.memory (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : σ.memory (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : σ.memory (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : σ.memory (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : σ.memory (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : σ.memory (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (aWords : ArcRecordWords σ.memory aE aC A) (bWords : ArcRecordWords σ.memory bE bC B)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodA : GoodPieces S E R A) (goodB : GoodPieces S E R B) :
    GeneratesAt (Adm L (mergeDepth d e)) (pairScanPhase wantMin H W) σ := by
  unfold pairScanPhase
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨c0, c2, c3, c4, c5, c6, c7, c8, c9, c10, keep1, -⟩ :=
    MemSpec.reached (pairScanSetup_spec order (by omega) loCell radiusCell aCount aEnds aCenters
      bCount bEnds bCenters seCell scCell) run₁
  have aWords1 : ArcRecordWords σ₁.memory aE aC A := ArcRecordWords.congr (fun s hs ↦ by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep1.read (by omega) (by omega) (by omega)) aWords
  have bWords1 : ArcRecordWords σ₁.memory bE bC B := ArcRecordWords.congr (fun s hs ↦ by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep1.read (by omega) (by omega) (by omega)) bWords
  let Lay : EnvelopeScanLayout := ⟨W, aE, aC, bE, bC, se, sc, A.length, B.length, scrCap⟩
  have space : EnvelopeScanSpace w Lay :=
    ⟨⟨aEAbove, aCAbove, bEAbove, bCAbove⟩, ⟨aEBelow, aCBelow, bEBelow, bCBelow⟩, scrOrdered, fits,
      by omega⟩
  exact scanEnvelopeProgram_gen (Lay := Lay) (top := hi) (f := f) (g := g) space le_rfl le_rfl room
    aValid bValid c0 c2 c3 c4 c5 c6 c7 c8 c9 c10 aWords1 bWords1 hS hR hE two four hlo goodA goodB

public theorem cbPairMerge_gen {H W aE aC bE bC se sc scrCap : ℕ} {wantMin : Bool}
    {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    (order : H + 18 ≤ W)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (scrOrdered : se + scrCap ≤ sc) (fits : sc + 2 * scrCap < 2 ^ w)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : σ.memory (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : σ.memory (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : σ.memory (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : σ.memory (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : σ.memory (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : σ.memory (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : σ.memory (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : σ.memory (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : σ.memory (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (aWords : ArcRecordWords σ.memory aE aC A) (bWords : ArcRecordWords σ.memory bE bC B)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodA : GoodPieces S E R A) (goodB : GoodPieces S E R B) :
    GeneratesAt (Adm L (mergeDepth d e)) (cbPairMerge wantMin H W) σ := by
  unfold cbPairMerge
  exact GeneratesAt.seq (pairScanPhase_gen order aEAbove aCAbove bEAbove bCAbove aEBelow aCBelow
    bEBelow bCBelow scrOrdered fits room aValid bValid loCell radiusCell aCount aEnds aCenters
    bCount bEnds bCenters seCell scCell aWords bWords hS hR hE two four hlo goodA goodB)
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

public theorem cbPairMerge_good {wantMin : Bool} {R lo : ℝ} {A B : List (ℝ × (ℝ × ℝ))}
    (goodA : GoodPieces S E R A) (goodB : GoodPieces S E R B) :
    GoodPieces S E R (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)) :=
  coalesceArcEnds_good (mergeLowerEnvelopeLists_good wantMin lo A B goodA goodB)

end Pair

section Fold

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem GeneratesAt.seq_spec {A : Set ℝ} {a b : Stmt} {σ : Store w}
    {P : ℕ → Mem w → Prop} (h : noNewS a = true) (spec : MemSpec a σ.memory P)
    (k : ∀ (σ' : Store w) (n : ℕ), P n σ'.memory → GeneratesAt A b σ') :
    GeneratesAt A (.seq a b) σ :=
  GeneratesAt.seq (GeneratesAt.of_noNew h σ) fun _ _ _ σ₁ _ run ↦ k σ₁ _ (MemSpec.reached spec run)

public theorem GeneratesAt.ite_cell {A : Set ℝ} {slot : ℕ} {x y : Stmt} {σ : Store w}
    {v : BitVec w} (fits : slot < 2 ^ w) (cell : σ.memory (BitVec.ofNat w slot) = some (.word v))
    (hx : v = 0 → ∀ σ' : Store w, σ'.memory = σ.memory → GeneratesAt A x σ')
    (hy : v ≠ 0 → ∀ σ' : Store w, σ'.memory = σ.memory → GeneratesAt A y σ') :
    GeneratesAt A (iteCell slot x y) σ := by
  unfold iteCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run ↦ ?_
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c) 0 7 fits cell
  obtain rfl := exec_det run e1
  refine GeneratesAt.ite (fun h ↦ hx ?_ _ m1) (fun u h nz ↦ hy ?_ _ m1)
  · rw [r0] at h
    simpa using h
  · rw [r0] at h
    simp only [Option.some.injEq, Value.word.injEq] at h
    subst h
    exact nz

public theorem foldMergeStep_gen {H W ae ac se sc oe oc scrCap outCap e' c' : ℕ}
    {wantMin : Bool} {R lo hi : ℝ} {p q : List (ℝ × (ℝ × ℝ))} {m : Mem w} {σ : Store w}
    (hm : σ.memory = m)
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    (eAbove : W + 17 ≤ e') (eBelow : e' + q.length ≤ ae) (cAbove : W + 17 ≤ c')
    (cBelow : c' + 2 * q.length ≤ ae)
    (accRoom : p.length ≤ outCap) (room : 2 * (p.length + q.length) ≤ scrCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (accMem : FoldAccMemory m H ae ac R lo hi (some p))
    (qCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w q.length)))
    (qE : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e')))
    (qC : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c')))
    (qWords : ArcRecordWords m e' c' q)
    (qValid : ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodP : GoodPieces S E R p) (goodQ : GoodPieces S E R q) :
    GeneratesAt (Adm L (mergeDepth d e)) (foldMergeStep wantMin H W) σ := by
  subst hm
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := space
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  obtain ⟨flag, count, words, f, fValid⟩ := accMem
  obtain ⟨g, gValid⟩ := qValid
  unfold foldMergeStep
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 14) (dst := H + 2) count)
    fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨-, m₁⟩ := h₁
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 12) (dst := H + 3)
    (v := BitVec.ofNat w ae) (by rw [m₁]; cell_read)) fun σ₂ k₂ h₂ ↦ ?_
  obtain ⟨-, m₂⟩ := h₂
  refine GeneratesAt.seq_spec (by rfl) (copyWordCell_spec (src := H + 13) (dst := H + 4)
    (v := BitVec.ofNat w ac) (by rw [m₂, m₁]; cell_read)) fun σ₃ k₃ h₃ ↦ ?_
  obtain ⟨-, m₃⟩ := h₃
  rw [m₂, m₁] at m₃
  exact cbPairMerge_gen (A := p) (B := q) (aE := ae) (aC := ac) (bE := e') (bC := c')
    (by omega) (by omega) (by omega) eAbove cAbove (by omega) (by omega) (by omega) (by omega)
    scrOrdered (by omega) room fValid gValid
    (by rw [m₃]; cell_read) (by rw [m₃]; cell_read) (by rw [m₃]; cell_read)
    (by rw [m₃]; cell_read) (by rw [m₃]; cell_read) (by rw [m₃]; cell_read)
    (by rw [m₃]; cell_read) (by rw [m₃]; cell_read) (by rw [m₃]; cell_read)
    (by rw [m₃]; cell_read)
    (ArcRecordWords.congr (fun s hs ↦ by
      rw [m₃]; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)
    (ArcRecordWords.congr (fun s hs ↦ by
      rw [m₃]; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) qWords)
    hS hR hE two four hlo goodP goodQ

public theorem foldMinBody_gen {H W off ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    {acc f : Option (List (ℝ × (ℝ × ℝ)))} {i p a : ℕ} {σ : Store w}
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (counter : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))))
    (cursor : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)))
    (pAbove : W + 17 ≤ p) (pBelow : p + 1 ≤ ae)
    (ptr : σ.memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w a)))
    (child : FoldChildMemory σ.memory (W + 17) ae (a + off) R lo hi f)
    (accMem : FoldAccMemory σ.memory H ae ac R lo hi acc)
    (accRoom : arcFieldPieceCount acc ≤ outCap)
    (scrRoom : 2 * (arcFieldPieceCount acc + arcFieldPieceCount f) ≤ scrCap)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodAcc : GoodField S E R acc) (goodF : GoodField S E R f) :
    GeneratesAt (Adm L (mergeDepth d e)) (foldMinBody H W off) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨dAbove, dBelow, e', c', packed, arrays⟩ := child
  unfold foldMinBody
  refine GeneratesAt.seq_spec (by rfl) (foldLoadChild_spec (i := i) (by omega) (by omega)
    (by omega) counter cursor ptr packed.descriptorCells) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨d0, d1, d2, c18, c19, s0, s8, keep, -⟩ := h₁
  have frame1 : FoldFrame H W ae oc outCap σ.memory σ₁.memory := foldFrame_of_load order s0 s8 keep
  have control1 := control.frame (by omega) frame1
  have accMem1 := accMem.of_load (by omega) accOrdered (by omega) accRoom s8 keep
  refine GeneratesAt.ite_cell (by omega) d0 (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ)
    fun nz τ hτ ↦ ?_
  cases f with
  | none => exact (nz rfl).elim
  | some q =>
    obtain ⟨-, qWords, -, -⟩ := packed.records
    obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
    have qWords1 : ArcRecordWords σ₁.memory e' c' q := ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
      qWords
    cases acc with
    | none =>
      refine GeneratesAt.ite_cell (by omega) (by rw [hτ]; exact accMem1)
        (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun nz' _ _ ↦ (nz' rfl).elim
    | some pa =>
      rw [foldPc_some, foldPc_some] at scrRoom
      rw [foldPc_some] at accRoom
      refine GeneratesAt.ite_cell (by omega) (by rw [hτ]; exact accMem1.1)
        (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun _ τ' hτ' ↦ ?_
      exact foldMergeStep_gen (wantMin := true) (hτ'.trans hτ) space eAbove eBelow cAbove cBelow
        accRoom scrRoom control1 accMem1 d0 d1 d2 qWords1 ⟨gq, qValid⟩ hS hR hE two four hlo
        (goodAcc pa rfl) (goodF q rfl)

@[expose] public def FoldMinInv (H W ae ac oc outCap vb : ℕ) (R lo hi : ℝ)
    (fs : List (Option (List (ℝ × (ℝ × ℝ))))) (m₀ : Mem w) (τ : Store w) : Prop :=
  ∃ i, i ≤ fs.length ∧
    τ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w i)) ∧
    τ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w (vb + (fs.length - i)))) ∧
    FoldAccMemory τ.memory H ae ac R lo hi (foldArcChildMin R lo (fs.take (fs.length - i))) ∧
    FoldFrame H W ae oc outCap m₀ τ.memory ∧
    τ.reg 6 = some (.word (BitVec.ofNat w i))

public theorem cbFoldMin_gen {H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {addr : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (foldArcChildMin R lo (fs.take j)) ≤ outCap)
    (scrRoom : ∀ j < fs.length, 2 * (arcFieldPieceCount (foldArcChildMin R lo (fs.take j)) +
      arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      σ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory σ.memory (W + 17) ae (addr j + off) R lo hi (fs.getD j none))
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodChildren : ∀ f ∈ fs, GoodField S E R f) :
    GeneratesAt (Adm L (mergeDepth d e)) (cbFoldMin H W off) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  have accSucc : ∀ j < fs.length, foldArcChildMin R lo (fs.take (j + 1)) =
      mergeArcFieldMin R lo (foldArcChildMin R lo (fs.take j)) (fs.getD j none) :=
    fun j hj ↦ foldl_take_succ _ none fs none j hj
  have goodAcc : ∀ j, GoodField S E R (foldArcChildMin R lo (fs.take j)) := fun j ↦
    foldArcChildMin_good lo _ fun f hf ↦ goodChildren f (List.mem_of_mem_take hf)
  have goodChild : ∀ j < fs.length, GoodField S E R (fs.getD j none) := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]
    exact goodChildren _ (List.getElem_mem hj)
  unfold cbFoldMin
  refine GeneratesAt.seq_spec (by rfl) (foldSetNone_spec (ae := ae) (ac := ac) (oc := oc)
    (outCap := outCap) (R := R) (lo := lo) (hi := hi) order (by omega)) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨acc1, frame1, same1, -⟩ := h₁
  have control1 := control.frame (by omega) frame1
  have count1 : σ₁.memory (BitVec.ofNat w (H + 18)) =
      some (.word (BitVec.ofNat w fs.length)) := by cell_read [same1.read]
  have base1 : σ₁.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)) := by
    cell_read [same1.read]
  have ptrs1 : ∀ j < fs.length,
      σ₁.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))) :=
    fun j hj ↦ by rw [frame1.keeps.read (by omega) (by omega) (by omega)]; exact ptrs j hj
  have children1 := fun j (hj : j < fs.length) ↦
    (children j hj).frame (frame1.keeps.same le_rfl (Or.inl le_rfl))
  unfold whileCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ₁) fun tape c k σ₂ c₂ run₂ ↦ ?_
  obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c) 6 7
    (show H + 18 < 2 ^ w by omega) count1
  obtain rfl := exec_det run₂ e2
  refine GeneratesAt.loop (P := FoldMinInv H W ae ac oc outCap vb R lo hi fs σ₁.memory) ?_ ?_
    ⟨fs.length, le_rfl, by rw [m2]; exact count1,
      by rw [m2, Nat.sub_self, Nat.add_zero]; exact base1,
      by rw [m2, Nat.sub_self, List.take_zero]; exact acc1, by rw [m2]; exact FoldFrame.refl _, r6⟩
  · rintro τ v ⟨i, hi, hc, hp, ha, hf, hr⟩ test nz
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
      cases i with
      | zero => exact (nz rfl).elim
      | succ n => exact ⟨n, rfl⟩
    have hj : fs.length - (i' + 1) < fs.length := by omega
    exact GeneratesAt.seq (foldMinBody_gen (off := off) space positive
      (control1.frame (by omega) hf) hc hp (by omega) (by omega)
      (by rw [hf.keeps.read (by omega) (by omega) (by omega)]; exact ptrs1 _ hj)
      ((children1 _ hj).frame (hf.keeps.same le_rfl (Or.inl le_rfl))) ha (accRoom _ (by omega))
      (scrRoom _ hj) hS hR hE two four hlo (goodAcc _) (goodChild _ hj))
      fun _ _ _ τ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) τ₁
  · rintro τ v tape c k τ' c' ⟨i, hi, hc, hp, ha, hf, hr⟩ test nz run
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
      cases i with
      | zero => exact (nz rfl).elim
      | succ n => exact ⟨n, rfl⟩
    have hj : fs.length - (i' + 1) < fs.length := by omega
    cases run with
    | seqNormal r₁ r₂ =>
      obtain ⟨acc', c18', c19', frame', -⟩ := MemSpec.reached
        ((foldMinBody_spec (off := off) space positive) _ _ i' _ _ τ.memory
          (control1.frame (by omega) hf) hc hp (by omega) (by omega)
          (by rw [hf.keeps.read (by omega) (by omega) (by omega)]; exact ptrs1 _ hj)
          ((children1 _ hj).frame (hf.keeps.same le_rfl (Or.inl le_rfl))) ha
          (accRoom _ (by omega)) (by rw [← accSucc _ hj]; exact accRoom _ (by omega))
          (scrRoom _ hj)) r₁
      rename_i τ₁ c₁ k₁ k₂
      obtain ⟨s3, e3, r6', m3, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c₁) 6 7
        (show H + 18 < 2 ^ w by omega) c18'
      obtain rfl := exec_det r₂ e3
      refine ⟨i', by omega, by rw [m3]; exact c18', ?_, ?_, by rw [m3]; exact hf.trans frame', r6'⟩
      · rw [m3, show vb + (fs.length - i') = vb + (fs.length - (i' + 1)) + 1 by omega]
        exact c19'
      · rw [m3, show fs.length - i' = fs.length - (i' + 1) + 1 by omega, accSucc _ hj]
        exact acc'

public theorem cbFoldMin_good {R lo : ℝ} {fs : List (Option (List (ℝ × (ℝ × ℝ))))}
    (goodChildren : ∀ f ∈ fs, GoodField S E R f) : GoodField S E R (foldArcChildMin R lo fs) :=
  foldArcChildMin_good lo fs goodChildren

end Fold

section Controls

@[expose] public noncomputable def midpointPromotedSpan (wantMin : Bool) (R lo hi : ℝ)
    (a b : ℝ × ℝ) : List (ℝ × (ℝ × ℝ)) :=
  ((lo + hi) / 2, a) :: mergeLowerArcSpan wantMin R lo hi a b

public theorem midpointPromoted_not_good :
    GoodPieces {((0 : ℝ), (0 : ℝ))} {0, 1} 1 (mergeLowerArcSpan true 1 0 1 (0, 0) (0, 0)) ∧
      ¬ GoodPieces {((0 : ℝ), (0 : ℝ))} {0, 1} 1 (midpointPromotedSpan true 1 0 1 (0, 0) (0, 0)) := by
  refine ⟨mergeLowerArcSpan_good true 0 1 (0, 0) (0, 0) rfl rfl (mem_cuts_of_mem (by simp)), ?_⟩
  intro good
  obtain ⟨-, cut⟩ := good ((0 + 1) / 2, (0, 0)) List.mem_cons_self
  rcases cut with inE | ⟨p, hp, q, hq, y, h⟩
  · rcases inE with h0 | h1
    · norm_num at h0
    · norm_num at h1
  · rw [Set.mem_singleton_iff] at hp hq
    subst hp hq
    simp [lowerCircularArcCrossing] at h

variable {w : ℕ}

@[expose] public def junkStore (σ : Store w) (junk : Mem w) (lo hi : ℕ) : Store w :=
  {σ with memory := fun x ↦ if lo ≤ x.toNat ∧ x.toNat < hi then junk x else σ.memory x}

public theorem junkStore_read (σ : Store w) (junk : Mem w) {lo hi a : ℕ} (fits : a < 2 ^ w)
    (below : a < lo) : (junkStore σ junk lo hi).memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  simp only [junkStore, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  split_ifs with h
  · exact absurd h.1 (by omega)
  · rfl

public theorem stale_scratch_free {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}
    {H W aE aC bE bC se sc scrCap top : ℕ} {wantMin : Bool}
    {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {σ : Store w} (junk : Mem w)
    (order : H + 18 ≤ W)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (scrOrdered : se + scrCap ≤ sc) (fits : sc + 2 * scrCap < 2 ^ w)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : σ.memory (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : σ.memory (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : σ.memory (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : σ.memory (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : σ.memory (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : σ.memory (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : σ.memory (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : σ.memory (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : σ.memory (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (aWords : ArcRecordWords σ.memory aE aC A) (bWords : ArcRecordWords σ.memory bE bC B)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodA : GoodPieces S E R A) (goodB : GoodPieces S E R B) :
    GeneratesAt (Adm L (mergeDepth d e)) (cbPairMerge wantMin H W) (junkStore σ junk se top) := by
  have r : ∀ a, a < se → (junkStore σ junk se top).memory (BitVec.ofNat w a) =
      σ.memory (BitVec.ofNat w a) := fun a ha ↦ junkStore_read σ junk (by omega) ha
  exact cbPairMerge_gen order aEAbove aCAbove bEAbove bCAbove aEBelow aCBelow bEBelow bCBelow
    scrOrdered fits room aValid bValid
    (by rw [r _ (by omega)]; exact loCell) (by rw [r _ (by omega)]; exact radiusCell)
    (by rw [r _ (by omega)]; exact aCount) (by rw [r _ (by omega)]; exact aEnds)
    (by rw [r _ (by omega)]; exact aCenters) (by rw [r _ (by omega)]; exact bCount)
    (by rw [r _ (by omega)]; exact bEnds) (by rw [r _ (by omega)]; exact bCenters)
    (by rw [r _ (by omega)]; exact seCell) (by rw [r _ (by omega)]; exact scCell)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact r s (by omega)) aWords)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact r s (by omega)) bWords)
    hS hR hE two four hlo goodA goodB

end Controls

#print axioms SegmentGenerated.prim_gen
#print axioms GeneratesAt.prim_gen
#print axioms GeneratesAt.of_noNew
#print axioms mergeLowerArcSpanRam_gen
#print axioms scanBody_gen
#print axioms scanLoop_gen
#print axioms scanEnvelopeProgram_gen
#print axioms pairScanPhase_gen
#print axioms pairCoalescePhase_gen
#print axioms pairMovePhase_gen
#print axioms cbPairMerge_gen
#print axioms cbPairMerge_good
#print axioms foldMergeStep_gen
#print axioms foldMinBody_gen
#print axioms cbFoldMin_gen
#print axioms cbFoldMin_good
#print axioms midpointPromoted_not_good
#print axioms stale_scratch_free

end UDG.Ram.BaseNPMergeSafe
