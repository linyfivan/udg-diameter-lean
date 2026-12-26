module

public import BeyondImp033NPIsolationAudit
public import MemSpecAudit
import all RealRam

namespace UDG.Ram

open BaselineAudit

variable {w : ℕ}

@[expose] public def SafeAtG (U : Catalogue w) (st : Stmt) (m : Mem w) : Prop :=
  ∀ (tape : BitTape) (c : ℕ) (σ : Store w) (k : ℕ) (out : Outcome w),
    σ.memory = m → Exec tape st σ c k out → ExecUG U tape st σ c k out

public theorem SafeAtG.toSafeAt {U : Catalogue w} {st : Stmt} {m : Mem w} (h : SafeAtG U st m) :
    SafeAt U st m :=
  fun tape c σ k out hm run ↦ (h tape c σ k out hm run).toExecU

public theorem SafeAtG.unit {U : Catalogue w} {st : Stmt} {m : Mem w}
    (entry : ∀ σ : Store w, σ.memory = m → U st σ) : SafeAtG U st m :=
  fun _ _ σ _ _ hm run ↦ .unit (entry σ hm) run

@[expose] public def PostOn (st : Stmt) (m : Mem w) (P : Mem w → Prop) : Prop :=
  ∀ (tape : BitTape) (c : ℕ) (σ : Store w) (k : ℕ) (σ' : Store w) (c' : ℕ),
    σ.memory = m → Exec tape st σ c k (.normal σ' c') → P σ'.memory

public theorem PostOn.mono {st : Stmt} {m : Mem w} {P P' : Mem w → Prop} (h : PostOn st m P)
    (imp : ∀ m', P m' → P' m') : PostOn st m P' :=
  fun tape c σ k σ' c' hm run ↦ imp _ (h tape c σ k σ' c' hm run)

public theorem PostOn.of_memSpec {st : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (h : MemSpec st m Q) : PostOn st m (fun m' ↦ ∃ k, Q k m') := by
  intro tape c σ k σ' c' hm run
  obtain ⟨k₀, out, run₀, q⟩ := h tape c σ hm
  obtain ⟨-, e⟩ := run₀.deterministic run
  obtain ⟨rfl, -⟩ := Outcome.normal.inj e
  exact ⟨k₀, q⟩

public theorem SafeAtG.seq {U : Catalogue w} {a d : Stmt} {m : Mem w} {P : Mem w → Prop}
    (ha : SafeAtG U a m) (post : PostOn a m P) (hd : ∀ m', P m' → SafeAtG U d m') :
    SafeAtG U (.seq a d) m := by
  intro tape c σ k out hm run
  cases run with
  | seqNormal r₁ r₂ =>
    exact .seqNormal (ha _ _ _ _ _ hm r₁) (hd _ (post _ _ _ _ _ _ hm r₁) _ _ _ _ _ rfl r₂)
  | seqReturned r₁ => exact .seqReturned (ha _ _ _ _ _ hm r₁)

public theorem SafeAtG.bind {U : Catalogue w} {a d : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (hs : MemSpec a m Q) (ha : SafeAtG U a m) (hd : ∀ k m', Q k m' → SafeAtG U d m') :
    SafeAtG U (.seq a d) m :=
  ha.seq (PostOn.of_memSpec hs) fun m' ⟨k, q⟩ ↦ hd k m' q

@[expose] public def Store.RegClean (σ : Store w) : Prop :=
  ∀ r v, σ.reg r = some v → ∃ u, v = .word u

private theorem evalWordBinary_word' {op : WordBinaryOp} {a b v : Value w}
    (h : evalWordBinary op a b = some v) : ∃ u, v = .word u := by
  cases a <;> cases b <;> cases op <;>
    simp only [evalWordBinary, comparisonWord, Option.some.injEq, reduceCtorEq] at h <;>
    first
      | exact ⟨_, h.symm⟩
      | (split at h <;> first | exact ⟨_, (Option.some.inj h).symm⟩ | cases h)

private theorem evalWordNot_word' {a v : Value w} (h : evalWordNot a = some v) :
    ∃ u, v = .word u := by
  cases a <;> simp only [evalWordNot, Option.some.injEq, reduceCtorEq] at h
  exact ⟨_, h.symm⟩

private theorem registerResult_next' {s t : MachineState w} {dst : Register}
    {result : Option (Value w)} (h : registerResult s dst result = .next t) :
    ∃ v, result = some v ∧ setReg s dst v = t := by
  cases result with
  | none => simp [registerResult] at h
  | some v => exact ⟨v, rfl, by simpa [registerResult] using h⟩

private theorem clean_setReg {σ σ' : Store w} {dst : Register} {v : Value w}
    (h : setReg (σ.at 0) dst v = σ'.at 1) (clean : σ.RegClean) (hv : ∃ u, v = .word u) :
    σ'.RegClean := by
  simp only [setReg, Store.at, MachineState.mk.injEq] at h
  obtain ⟨-, hreg, -⟩ := h
  intro r x hr
  rw [← hreg] at hr
  dsimp only at hr
  split_ifs at hr
  · obtain ⟨u, rfl⟩ := hv
    exact ⟨u, (Option.some.inj hr).symm⟩
  · exact clean r x hr

private theorem step_clean {i : Instruction} {σ σ' : Store w} (hf : i.RealFree = true)
    (straight : i.IsStraight) (clean : σ.RegClean)
    (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) :
    σ'.RegClean ∧ GlueOperandsOK i σ := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  cases i <;> dsimp only at step
  case realConst | realBinary | realUnary | wordToReal | realToWord =>
    exact absurd hf (by simp [Instruction.RealFree])
  case wordConst dst value =>
    split at step
    · exact ⟨clean_setReg (Action.next.inj step) clean ⟨_, rfl⟩, trivial⟩
    · cases step
  case wordBinary op dst x y =>
    obtain ⟨v, hres, hset⟩ := registerResult_next' step
    have hw : ∃ u, v = .word u := by
      rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
        simp [Store.at, hx, hy] at hres
      exact evalWordBinary_word' hres
    exact ⟨clean_setReg hset clean hw, trivial⟩
  case wordNot dst src =>
    obtain ⟨v, hres, hset⟩ := registerResult_next' step
    have hw : ∃ u, v = .word u := by
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      exact evalWordNot_word' hres
    exact ⟨clean_setReg hset clean hw, trivial⟩
  case load tag dst address =>
    cases tag
    case real => exact absurd hf (by simp [Instruction.RealFree])
    case word =>
      split at step
      next a ha =>
        obtain ⟨v, hres, hset⟩ := registerResult_next' step
        have hw : ∃ u, v = .word u := by
          rcases hma : σ.memory a with _ | u
          · simp [Store.at, hma] at hres
          · cases u <;> simp [Store.at, hma, Option.filter, matchesTag] at hres
            exact ⟨_, hres.symm⟩
        exact ⟨clean_setReg hset clean hw, trivial⟩
      next => cases step
  case store address src =>
    split at step
    next a v ha hv =>
      simp only [Store.at, Action.next.injEq, MachineState.mk.injEq] at step
      obtain ⟨-, hreg, -⟩ := step
      refine ⟨fun r x hr ↦ clean r x (by rw [hreg]; exact hr), ?_⟩
      obtain ⟨u, rfl⟩ := clean src v hv
      exact ⟨u, hv⟩
    next => cases step
  case jump => exact (straight : False).elim
  case branch => exact (straight : False).elim
  case readBit => cases step
  case returnFinite => exact (straight : False).elim
  case returnInfinity => exact (straight : False).elim

private theorem read_clean {i : Instruction} {σ σ' : Store w} {resume : Bool → MachineState w}
    {b : Bool} (clean : σ.RegClean) (step : machineStep #[i] (σ.at 0) = .readBit resume)
    (resumed : resume b = σ'.at 1) : σ'.RegClean := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  cases i with
  | readBit dst =>
    simp only [Action.readBit.injEq] at step
    subst step
    exact clean_setReg resumed clean ⟨_, rfl⟩
  | wordConst dst value => simp only [Store.at] at step; split at step <;> cases step
  | realConst => cases step
  | wordBinary | wordNot | realBinary | realUnary | wordToReal | realToWord =>
    simp only [registerResult] at step; split at step <;> cases step
  | load tag dst address =>
    simp only [Store.at] at step
    split at step
    · simp only [registerResult] at step; split at step <;> cases step
    · cases step
  | store address src => simp only [Store.at] at step; split at step <;> cases step
  | jump => cases step
  | branch => simp only [Store.at] at step; split at step <;> cases step
  | returnFinite => simp only [Store.at] at step; split at step <;> cases step
  | returnInfinity => cases step

private theorem glue_sub {i : Instruction} {τ σ : Store w} (h : GlueOperandsOK i τ)
    (sub : τ.Sub σ) : GlueOperandsOK i σ := by
  cases i
  case store address src =>
    obtain ⟨v, hv⟩ := h
    exact ⟨v, sub.1 _ _ hv⟩
  all_goals trivial

private theorem store_at_eq' {u : MachineState w} {pc : ℕ} (h : u.pc = pc) :
    u = u.store.at pc := by
  cases u
  simp_all [Store.at, MachineState.store]

private def OutClean : Outcome w → Prop
  | .normal τ _ => τ.RegClean
  | .returned _ => True

private theorem realFree_sub_aux {U : Catalogue w} {tape : BitTape} {st : Stmt} {τ : Store w}
    {c k : ℕ} {out : Outcome w} (run : Exec tape st τ c k out) :
    st.RealFree = true → τ.RegClean → ∀ σ : Store w, τ.Sub σ →
      ∃ out', ExecUG U tape st σ c k out' ∧ Outcome.Sim τ σ out out' ∧ OutClean out := by
  induction run with
  | @prim i τ τ' c straight step =>
    intro hf clean σ h
    obtain ⟨cl', glue⟩ := step_clean hf straight clean step
    have sim := machineStep_sim #[i] (h.at 0)
    rw [step] at sim
    obtain ⟨u', e, sub, fr⟩ := sim
    have pc : u'.pc = 1 := sub.1.symm
    rw [store_at_eq' pc] at e
    exact ⟨_, .prim hf straight (glue_sub glue h) e, ⟨u'.store, rfl, sub.2, fr⟩, cl'⟩
  | @primRead i τ τ' c resume straight step resumed =>
    intro hf clean σ h
    have cl' := read_clean clean step resumed
    have sim := machineStep_sim #[i] (h.at 0)
    rw [step] at sim
    obtain ⟨g, e, hg⟩ := sim
    obtain ⟨sub, fr⟩ := hg (tape c)
    rw [resumed] at sub fr
    have pc : (g (tape c)).pc = 1 := sub.1.symm
    exact ⟨_, .primRead hf straight e (store_at_eq' pc), ⟨_, rfl, sub.2, fr⟩, cl'⟩
  | ret step =>
    intro _ _ σ h
    exact ⟨_, .ret (machineStep_sim_ret (h.at 0) step), rfl, trivial⟩
  | retInf =>
    intro _ _ _ _
    exact ⟨_, .retInf, rfl, trivial⟩
  | seqNormal _ _ ih₁ ih₂ =>
    intro hf clean σ h
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    obtain ⟨o₁, e₁, ⟨σ₁, rfl, sub₁, fr₁⟩, cl₁⟩ := ih₁ hf.1 clean σ h
    obtain ⟨o₂, e₂, sim₂, cl₂⟩ := ih₂ hf.2 cl₁ σ₁ sub₁
    exact ⟨o₂, .seqNormal e₁ e₂, sim₂.frame fr₁, cl₂⟩
  | seqReturned _ ih =>
    intro hf clean σ h
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    obtain ⟨o, e, rfl, -⟩ := ih hf.1 clean σ h
    exact ⟨_, .seqReturned e, rfl, trivial⟩
  | iteZeroNormal test _ ih =>
    intro hf clean σ h
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    obtain ⟨o, e, ⟨σ', rfl, sub, fr⟩, cl⟩ := ih hf.1 clean σ h
    exact ⟨_, .iteZeroNormal (h.1 _ _ test) e, ⟨σ', rfl, sub, fr⟩, cl⟩
  | iteZeroReturned test _ ih =>
    intro hf clean σ h
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    obtain ⟨o, e, rfl, -⟩ := ih hf.1 clean σ h
    exact ⟨_, .iteZeroReturned (h.1 _ _ test) e, rfl, trivial⟩
  | iteNonzero test nz _ ih =>
    intro hf clean σ h
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    obtain ⟨o, e, sim, cl⟩ := ih hf.2 clean σ h
    exact ⟨o, .iteNonzero (h.1 _ _ test) nz e, sim, cl⟩
  | loopExit test =>
    intro _ clean σ h
    exact ⟨_, .loopExit (h.1 _ _ test), ⟨_, rfl, h, Store.Frame.refl _ _⟩, clean⟩
  | loopNormal test nz _ _ ihb ihl =>
    intro hf clean σ h
    obtain ⟨o₁, e₁, ⟨σ₁, rfl, sub₁, fr₁⟩, cl₁⟩ := ihb hf clean σ h
    obtain ⟨o₂, e₂, sim₂, cl₂⟩ := ihl hf cl₁ σ₁ sub₁
    exact ⟨o₂, .loopNormal (h.1 _ _ test) nz e₁ e₂, sim₂.frame fr₁, cl₂⟩
  | loopReturned test nz _ ih =>
    intro hf clean σ h
    obtain ⟨o, e, rfl, -⟩ := ih hf clean σ h
    exact ⟨_, .loopReturned (h.1 _ _ test) nz e, rfl, trivial⟩

public theorem ExecUG.of_realFree_sub {U : Catalogue w} {tape : BitTape} {st : Stmt}
    {τ : Store w} {c k : ℕ} {out : Outcome w} (hf : st.RealFree = true)
    (run : Exec tape st τ c k out) (clean : τ.RegClean) {σ : Store w} (h : τ.Sub σ) :
    ∃ out', ExecUG U tape st σ c k out' ∧ Outcome.Sim τ σ out out' := by
  obtain ⟨out', e, sim, -⟩ := realFree_sub_aux (U := U) run hf clean σ h
  exact ⟨out', e, sim⟩

public theorem ExecUG.of_realFree_clean {U : Catalogue w} {tape : BitTape} {st : Stmt}
    {σ : Store w} {c k : ℕ} {out : Outcome w} (hf : st.RealFree = true)
    (run : Exec tape st σ c k out) (clean : σ.RegClean) : ExecUG U tape st σ c k out := by
  obtain ⟨out', e, -⟩ := ExecUG.of_realFree_sub (U := U) hf run clean (Store.Sub.refl σ)
  obtain ⟨-, rfl⟩ := e.toExecU.toExec.deterministic run
  exact e

@[expose] public def Store.erasedRegs (m : Mem w) : Store w := ⟨fun _ ↦ none, m⟩

public theorem Store.erasedRegs_clean (m : Mem w) : (Store.erasedRegs m).RegClean := by
  intro r v h
  simp [Store.erasedRegs] at h

public theorem Store.erasedRegs_sub {σ : Store w} {m : Mem w} (hm : σ.memory = m) :
    (Store.erasedRegs m).Sub σ :=
  ⟨fun r v h ↦ by simp [Store.erasedRegs] at h, fun a v h ↦ by rw [hm]; exact h⟩

public theorem SafeAtG.of_realFree_erased {U : Catalogue w} {st : Stmt} {m : Mem w}
    (hf : st.RealFree = true)
    (total : ∀ (tape : BitTape) (c : ℕ) (σ : Store w) (k : ℕ) (out : Outcome w),
      σ.memory = m → Exec tape st σ c k out →
      ∃ k' out', Exec tape st (Store.erasedRegs m) c k' out') :
    SafeAtG U st m := by
  intro tape c σ k out hm run
  obtain ⟨k', out', run'⟩ := total tape c σ k out hm run
  obtain ⟨out'', e, -⟩ :=
    ExecUG.of_realFree_sub (U := U) hf run' (Store.erasedRegs_clean m) (Store.erasedRegs_sub hm)
  obtain ⟨rfl, rfl⟩ := e.toExecU.toExec.deterministic run
  exact e

public theorem SafeAtG.of_realFree_memSpec {U : Catalogue w} {st : Stmt} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (hf : st.RealFree = true) (hs : MemSpec st m Q) : SafeAtG U st m :=
  SafeAtG.of_realFree_erased hf fun tape c _ _ _ _ _ ↦ by
    obtain ⟨k, out, run, -⟩ := hs tape c (Store.erasedRegs m) rfl
    exact ⟨k, _, run⟩

public abbrev Mask := Register → Bool

@[expose] public def Mask.set (M : Mask) (d : Register) (b : Bool) : Mask :=
  fun r ↦ if r = d then b else M r

@[expose] public def Instruction.dst? : Instruction → Option Register
  | .wordConst d _ | .realConst d _ | .wordBinary _ d _ _ | .wordNot d _ | .realBinary _ d _ _
  | .realUnary _ d _ | .wordToReal d _ | .realToWord d _ | .load _ d _ | .readBit d => some d
  | _ => none

@[expose] public def Stmt.writes : Stmt → Register → Bool
  | .prim i, r => decide (i.dst? = some r)
  | .ret _, _ | .retInf, _ => false
  | .seq a b, r => a.writes r || b.writes r
  | .ite _ a b, r => a.writes r || b.writes r
  | .loop _ b, r => b.writes r

@[expose] public def Instruction.post (i : Instruction) (M : Mask × Mask) : Mask × Mask :=
  match i with
  | .wordConst d v => (M.1.set d true, M.2.set d (decide (v ≠ 0)))
  | i => match i.dst? with
    | some d => (M.1.set d true, M.2.set d false)
    | none => M

@[expose] public def Stmt.headMask (b : Stmt) (M : Mask × Mask) : Mask × Mask :=
  (fun r ↦ M.1 r && !b.writes r, fun r ↦ M.2 r && !b.writes r)

@[expose] public def Stmt.gPost : Stmt → Mask × Mask → Mask × Mask
  | .prim i, M => i.post M
  | .ret _, M | .retInf, M => M
  | .seq a b, M => b.gPost (a.gPost M)
  | .ite _ a b, M =>
    (fun r ↦ (a.gPost M).1 r && (b.gPost M).1 r, fun r ↦ (a.gPost M).2 r && (b.gPost M).2 r)
  | .loop t b, M => if M.2 t then b.gPost (b.headMask M) else b.headMask M

@[expose] public def Stmt.gCheck : Stmt → Mask × Mask → Bool
  | .prim (.store _ s), M => M.1 s
  | .prim _, _ => true
  | .ret _, _ | .retInf, _ => true
  | .seq a b, M => a.gCheck M && b.gCheck (a.gPost M)
  | .ite _ a b, M => a.gCheck M && b.gCheck M
  | .loop _ b, M => b.gCheck (b.headMask M)

@[expose] public def MaskOK (M : Mask × Mask) (σ : Store w) : Prop :=
  (∀ r, M.1 r = true → ∀ v, σ.reg r = some v → ∃ u, v = .word u) ∧
    ∀ r, M.2 r = true → ∃ u, σ.reg r = some (.word u) ∧ u ≠ 0

public theorem MaskOK.bot (σ : Store w) : MaskOK (fun _ ↦ false, fun _ ↦ false) σ :=
  ⟨fun _ h ↦ absurd h (by simp), fun _ h ↦ absurd h (by simp)⟩

private theorem MaskOK.mono {M M' : Mask × Mask} {σ : Store w} (h : MaskOK M σ)
    (h1 : ∀ r, M'.1 r = true → M.1 r = true) (h2 : ∀ r, M'.2 r = true → M.2 r = true) :
    MaskOK M' σ :=
  ⟨fun r hr ↦ h.1 r (h1 r hr), fun r hr ↦ h.2 r (h2 r hr)⟩

private theorem post_other {i : Instruction} {M : Mask × Mask} {r : Register}
    (h : i.dst? ≠ some r) : (i.post M).1 r = M.1 r ∧ (i.post M).2 r = M.2 r := by
  cases i <;> simp_all [Instruction.post, Instruction.dst?, Mask.set, eq_comm]

private theorem gPost_keep (st : Stmt) : ∀ (M : Mask × Mask) (r : Register), st.writes r = false →
    (M.1 r = true → (st.gPost M).1 r = true) ∧ (M.2 r = true → (st.gPost M).2 r = true) := by
  induction st with
  | prim i =>
    intro M r hw
    have := post_other (M := M) (by simpa [Stmt.writes] using hw)
    simp only [Stmt.gPost, this]
    exact ⟨id, id⟩
  | ret | retInf => intro M r _; exact ⟨id, id⟩
  | seq a b iha ihb =>
    intro M r hw
    simp only [Stmt.writes, Bool.or_eq_false_iff] at hw
    have ha := iha M r hw.1
    have hb := ihb (a.gPost M) r hw.2
    exact ⟨fun h ↦ hb.1 (ha.1 h), fun h ↦ hb.2 (ha.2 h)⟩
  | ite t a b iha ihb =>
    intro M r hw
    simp only [Stmt.writes, Bool.or_eq_false_iff] at hw
    have ha := iha M r hw.1
    have hb := ihb M r hw.2
    simp only [Stmt.gPost, Bool.and_eq_true]
    exact ⟨fun h ↦ ⟨ha.1 h, hb.1 h⟩, fun h ↦ ⟨ha.2 h, hb.2 h⟩⟩
  | loop t b ih =>
    intro M r hw
    simp only [Stmt.writes] at hw
    have hh := ih (b.headMask M) r hw
    simp only [Stmt.gPost]
    split
    · exact ⟨fun h ↦ hh.1 (by simp [Stmt.headMask, h, hw]),
        fun h ↦ hh.2 (by simp [Stmt.headMask, h, hw])⟩
    · exact ⟨fun h ↦ by simp [Stmt.headMask, h, hw], fun h ↦ by simp [Stmt.headMask, h, hw]⟩

private theorem setReg_reg {σ σ' : Store w} {dst : Register} {v : Value w}
    (h : setReg (σ.at 0) dst v = σ'.at 1) (r : Register) :
    σ'.reg r = if r = dst then some v else σ.reg r := by
  simp only [setReg, Store.at, MachineState.mk.injEq] at h
  rw [← h.2.1]

private theorem step_regs {i : Instruction} {σ σ' : Store w} (hf : i.RealFree = true)
    (straight : i.IsStraight) (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) :
    (∀ r, i.dst? ≠ some r → σ'.reg r = σ.reg r) ∧
    (∀ d, i.dst? = some d → ∃ u, σ'.reg d = some (.word u) ∧
      ∀ v, i = .wordConst d v → v ≠ 0 → u ≠ 0) ∧
    (∀ a s, i = .store a s → ∃ v, σ.reg s = some v) := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  have wordDst : ∀ {d : Register} {v : Value w}, setReg (σ.at 0) d v = σ'.at 1 →
      (∃ u, v = .word u) → i.dst? = some d → (∀ x, i ≠ .wordConst d x) →
      (∀ r, i.dst? ≠ some r → σ'.reg r = σ.reg r) ∧
      (∀ d', i.dst? = some d' → ∃ u, σ'.reg d' = some (.word u) ∧
        ∀ v, i = .wordConst d' v → v ≠ 0 → u ≠ 0) ∧
      (∀ a s, i = .store a s → ∃ v, σ.reg s = some v) := by
    intro d v hset ⟨u, hu⟩ hd notConst
    refine ⟨fun r hr ↦ ?_, fun d' hd' ↦ ?_, fun a s hs ↦ (by subst hs; cases hd)⟩
    · rw [setReg_reg hset r]
      split_ifs with e
      · subst e; exact absurd hd hr
      · rfl
    · rw [hd] at hd'
      cases hd'
      exact ⟨u, by simp [setReg_reg hset d, hu], fun x hx ↦ absurd hx (notConst x)⟩
  cases i <;> dsimp only at step
  case realConst | realBinary | realUnary | wordToReal | realToWord =>
    exact absurd hf (by simp [Instruction.RealFree])
  case wordConst dst value =>
    split at step
    · rename_i fits
      have hset := Action.next.inj step
      refine ⟨fun r hr ↦ ?_, fun d hd ↦ ?_, fun a s hs ↦ (by cases hs)⟩
      · rw [setReg_reg hset r]
        split_ifs with e
        · subst e; exact absurd rfl hr
        · rfl
      · simp only [Instruction.dst?, Option.some.injEq] at hd
        subst hd
        refine ⟨BitVec.ofNat w value, by simp [setReg_reg hset dst], fun v hv nz ↦ ?_⟩
        cases hv
        exact ofNat_word_ne_zero (Nat.pos_of_ne_zero nz) fits
    · cases step
  case wordBinary op dst x y =>
    obtain ⟨v, hres, hset⟩ := registerResult_next' step
    have hw : ∃ u, v = .word u := by
      rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
        simp [Store.at, hx, hy] at hres
      exact evalWordBinary_word' hres
    exact wordDst hset hw rfl (fun _ h ↦ by cases h)
  case wordNot dst src =>
    obtain ⟨v, hres, hset⟩ := registerResult_next' step
    have hw : ∃ u, v = .word u := by
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      exact evalWordNot_word' hres
    exact wordDst hset hw rfl (fun _ h ↦ by cases h)
  case load tag dst address =>
    cases tag
    case real => exact absurd hf (by simp [Instruction.RealFree])
    case word =>
      split at step
      next a ha =>
        obtain ⟨v, hres, hset⟩ := registerResult_next' step
        have hw : ∃ u, v = .word u := by
          rcases hma : σ.memory a with _ | u
          · simp [Store.at, hma] at hres
          · cases u <;> simp [Store.at, hma, Option.filter, matchesTag] at hres
            exact ⟨_, hres.symm⟩
        exact wordDst hset hw rfl (fun _ h ↦ by cases h)
      next => cases step
  case store address src =>
    split at step
    next a v ha hv =>
      simp only [Store.at, Action.next.injEq, MachineState.mk.injEq] at step
      obtain ⟨-, hreg, -⟩ := step
      refine ⟨fun r _ ↦ (by rw [← hreg]), fun d hd ↦ (by cases hd), fun a' s hs ↦ ?_⟩
      cases hs
      exact ⟨v, hv⟩
    next => cases step
  case jump => exact (straight : False).elim
  case branch => exact (straight : False).elim
  case readBit => cases step
  case returnFinite => exact (straight : False).elim
  case returnInfinity => exact (straight : False).elim

private theorem read_regs {i : Instruction} {σ σ' : Store w} {resume : Bool → MachineState w}
    {b : Bool} (step : machineStep #[i] (σ.at 0) = .readBit resume)
    (resumed : resume b = σ'.at 1) :
    ∃ d u, i = .readBit d ∧ ∀ r, σ'.reg r = if r = d then some (.word u) else σ.reg r := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  cases i with
  | readBit dst =>
    simp only [Action.readBit.injEq] at step
    subst step
    exact ⟨dst, _, rfl, setReg_reg resumed⟩
  | wordConst dst value => simp only [Store.at] at step; split at step <;> cases step
  | realConst => cases step
  | wordBinary | wordNot | realBinary | realUnary | wordToReal | realToWord =>
    simp only [registerResult] at step; split at step <;> cases step
  | load tag dst address =>
    simp only [Store.at] at step
    split at step
    · simp only [registerResult] at step; split at step <;> cases step
    · cases step
  | store address src => simp only [Store.at] at step; split at step <;> cases step
  | jump => cases step
  | branch => simp only [Store.at] at step; split at step <;> cases step
  | returnFinite => simp only [Store.at] at step; split at step <;> cases step
  | returnInfinity => cases step

private theorem prim_post {i : Instruction} {σ σ' : Store w} {M : Mask × Mask}
    (hM : MaskOK M σ)
    (same : ∀ r, i.dst? ≠ some r → σ'.reg r = σ.reg r)
    (dst : ∀ d, i.dst? = some d → ∃ u, σ'.reg d = some (.word u) ∧
      ∀ v, i = .wordConst d v → v ≠ 0 → u ≠ 0) :
    MaskOK (i.post M) σ' := by
  constructor
  · intro r hr v hv
    by_cases hd : i.dst? = some r
    · obtain ⟨u, hu, -⟩ := dst r hd
      rw [hu] at hv
      exact ⟨u, (Option.some.inj hv).symm⟩
    · rw [(post_other hd).1] at hr
      rw [same r hd] at hv
      exact hM.1 r hr v hv
  · intro r hr
    by_cases hd : i.dst? = some r
    · obtain ⟨u, hu, nz⟩ := dst r hd
      refine ⟨u, hu, ?_⟩
      cases i <;> simp only [Instruction.dst?, Option.some.injEq, reduceCtorEq] at hd <;>
        subst hd <;> simp [Instruction.post, Instruction.dst?, Mask.set] at hr
      exact nz _ rfl hr
    · rw [(post_other hd).2] at hr
      rw [same r hd]
      exact hM.2 r hr

public theorem gSound {U : Catalogue w} (st : Stmt) : st.RealFree = true →
    ∀ (M : Mask × Mask), st.gCheck M = true →
    ∀ {tape : BitTape} {σ : Store w} {c k : ℕ} {out : Outcome w}, MaskOK M σ →
      Exec tape st σ c k out →
      ExecUG U tape st σ c k out ∧ ∀ σ' c', out = .normal σ' c' → MaskOK (st.gPost M) σ' := by
  induction st with
  | prim i =>
    intro hf M hc tape σ c k out hM run
    cases run with
    | prim straight step =>
      obtain ⟨same, dst, src⟩ := step_regs hf straight step
      have glue : GlueOperandsOK i σ := by
        cases i
        case store a s =>
          obtain ⟨v, hv⟩ := src a s rfl
          obtain ⟨u, rfl⟩ := hM.1 s hc v hv
          exact ⟨u, hv⟩
        all_goals trivial
      exact ⟨.prim hf straight glue step, fun σ' c' e ↦ by
        cases e; exact prim_post hM same dst⟩
    | primRead straight step resumed =>
      obtain ⟨d, u, rfl, hreg⟩ := read_regs step resumed
      refine ⟨.primRead hf straight step resumed, fun σ' c' e ↦ ?_⟩
      cases e
      refine prim_post hM (fun r hr ↦ ?_) (fun d' hd' ↦ ?_)
      · rw [hreg r]
        split_ifs with e
        · subst e; exact absurd rfl hr
        · rfl
      · simp only [Instruction.dst?, Option.some.injEq] at hd'
        subst hd'
        exact ⟨u, by simp [hreg], fun v hv ↦ by cases hv⟩
  | ret src =>
    intro _ M _ tape σ c k out _ run
    cases run with
    | ret step => exact ⟨.ret step, fun _ _ e ↦ by cases e⟩
  | retInf =>
    intro _ M _ tape σ c k out _ run
    cases run with
    | retInf => exact ⟨.retInf, fun _ _ e ↦ by cases e⟩
  | seq a b iha ihb =>
    intro hf M hc tape σ c k out hM run
    simp only [Stmt.RealFree, Stmt.gCheck, Bool.and_eq_true] at hf hc
    cases run with
    | seqNormal r₁ r₂ =>
      obtain ⟨e₁, p₁⟩ := iha hf.1 M hc.1 hM r₁
      obtain ⟨e₂, p₂⟩ := ihb hf.2 _ hc.2 (p₁ _ _ rfl) r₂
      exact ⟨.seqNormal e₁ e₂, p₂⟩
    | seqReturned r₁ =>
      exact ⟨.seqReturned (iha hf.1 M hc.1 hM r₁).1, fun _ _ e ↦ by cases e⟩
  | ite t a b iha ihb =>
    intro hf M hc tape σ c k out hM run
    simp only [Stmt.RealFree, Stmt.gCheck, Bool.and_eq_true] at hf hc
    have meet₁ : ∀ σ' : Store w, MaskOK (a.gPost M) σ' → MaskOK (Stmt.gPost (.ite t a b) M) σ' :=
      fun σ' h ↦ h.mono (fun r hr ↦ by simp only [Stmt.gPost, Bool.and_eq_true] at hr; exact hr.1)
        (fun r hr ↦ by simp only [Stmt.gPost, Bool.and_eq_true] at hr; exact hr.1)
    have meet₂ : ∀ σ' : Store w, MaskOK (b.gPost M) σ' → MaskOK (Stmt.gPost (.ite t a b) M) σ' :=
      fun σ' h ↦ h.mono (fun r hr ↦ by simp only [Stmt.gPost, Bool.and_eq_true] at hr; exact hr.2)
        (fun r hr ↦ by simp only [Stmt.gPost, Bool.and_eq_true] at hr; exact hr.2)
    cases run with
    | iteZeroNormal test rx =>
      obtain ⟨e, p⟩ := iha hf.1 M hc.1 hM rx
      exact ⟨.iteZeroNormal test e, fun σ' c' h ↦ by cases h; exact meet₁ _ (p _ _ rfl)⟩
    | iteZeroReturned test rx =>
      exact ⟨.iteZeroReturned test (iha hf.1 M hc.1 hM rx).1, fun _ _ e ↦ by cases e⟩
    | iteNonzero test nz ry =>
      obtain ⟨e, p⟩ := ihb hf.2 M hc.2 hM ry
      exact ⟨.iteNonzero test nz e, fun σ' c' h ↦ meet₂ _ (p σ' c' h)⟩
  | loop t b ih =>
    intro hf M hc tape σ c k out hM run
    simp only [Stmt.RealFree] at hf
    simp only [Stmt.gCheck] at hc
    let H := b.headMask M
    let G := b.gPost H

    have keep : ∀ σ' : Store w, MaskOK G σ' → MaskOK H σ' := fun σ' h ↦ h.mono
      (fun r hr ↦ by
        simp only [H, Stmt.headMask, Bool.and_eq_true, Bool.not_eq_true'] at hr
        exact (gPost_keep b H r hr.2).1 (by simp [H, Stmt.headMask, hr.1, hr.2]))
      (fun r hr ↦ by
        simp only [H, Stmt.headMask, Bool.and_eq_true, Bool.not_eq_true'] at hr
        exact (gPost_keep b H r hr.2).2 (by simp [H, Stmt.headMask, hr.1, hr.2]))
    have aux : ∀ {σ : Store w} {c k : ℕ} {out : Outcome w},
        Exec tape (.loop t b) σ c k out → MaskOK H σ →
        ExecUG U tape (.loop t b) σ c k out ∧
          ∀ σ' c', out = .normal σ' c' → MaskOK H σ' ∧
            ((MaskOK G σ ∨ ∃ u, σ.reg t = some (.word u) ∧ u ≠ 0) → MaskOK G σ') := by
      intro σ c k out run
      generalize hst : Stmt.loop t b = st at run
      induction run with
      | prim | primRead | ret | retInf | seqNormal | seqReturned | iteZeroNormal
      | iteZeroReturned | iteNonzero => cases hst
      | loopExit test =>
        cases hst
        intro hH
        refine ⟨.loopExit test, fun σ' c' e ↦ ?_⟩
        cases e
        refine ⟨hH, fun hG ↦ ?_⟩
        rcases hG with hG | ⟨u, hu, nz⟩
        · exact hG
        · rw [test] at hu
          cases hu
          exact absurd rfl nz
      | loopNormal test nz rb rl _ ihl =>
        cases hst
        intro hH
        obtain ⟨eb, pb⟩ := ih hf H hc hH rb
        have hG₁ := pb _ _ rfl
        obtain ⟨el, pl⟩ := ihl rfl (keep _ hG₁)
        exact ⟨.loopNormal test nz eb el, fun σ' c' e ↦
          ⟨(pl σ' c' e).1, fun _ ↦ (pl σ' c' e).2 (.inl hG₁)⟩⟩
      | loopReturned test nz rb _ =>
        cases hst
        intro hH
        exact ⟨.loopReturned test nz (ih hf H hc hH rb).1, fun _ _ e ↦ by cases e⟩
    have hH : MaskOK H σ := hM.mono
      (fun r hr ↦ by simp only [H, Stmt.headMask, Bool.and_eq_true] at hr; exact hr.1)
      (fun r hr ↦ by simp only [H, Stmt.headMask, Bool.and_eq_true] at hr; exact hr.1)
    obtain ⟨e, p⟩ := aux run hH
    refine ⟨e, fun σ' c' h ↦ ?_⟩
    by_cases ht : M.2 t = true
    · simp only [Stmt.gPost, ht, ite_true]
      exact (p σ' c' h).2 (.inr (hM.2 t ht))
    · simp only [Stmt.gPost, ht]
      exact (p σ' c' h).1

public theorem SafeAtG.of_realFree_check {U : Catalogue w} {st : Stmt} {m : Mem w}
    (hf : st.RealFree = true) (hc : st.gCheck (fun _ ↦ false, fun _ ↦ false) = true) :
    SafeAtG U st m :=
  fun _ _ σ _ _ _ run ↦ (gSound st hf _ hc (MaskOK.bot σ) run).1

public theorem bernFamily_gCheck :
    (bernFamilyProgram low74Sampler).gCheck (fun _ ↦ false, fun _ ↦ false) = true := by decide

public theorem SafeAtG.bernFamily {U : Catalogue w} {m : Mem w} :
    SafeAtG U (bernFamilyProgram low74Sampler) m :=
  SafeAtG.of_realFree_check (by decide) bernFamily_gCheck

public theorem loadRankArcControl_realFree (dst scratch : Register) (slot : ℕ) :
    (loadRankArcControl dst scratch slot).RealFree = true := rfl

public theorem SafeAtG.loadControl {U : Catalogue w} {dst scratch : Register} {slot : ℕ}
    {m : Mem w} {v : BitVec w} (fits : slot < 2 ^ w)
    (cell : m (BitVec.ofNat w slot) = some (.word v)) :
    SafeAtG U (loadRankArcControl dst scratch slot) m :=
  SafeAtG.of_realFree_erased (loadRankArcControl_realFree dst scratch slot)
    fun tape c _ _ _ _ _ ↦ by
      obtain ⟨out, run, -⟩ := loadRankArcControl_exec (σ := Store.erasedRegs m) (tape := tape)
        (cursor := c) dst scratch fits cell
      exact ⟨_, _, run⟩

public theorem SafeAtG.iteCell {U : Catalogue w} {slot : ℕ} {x y : Stmt} {m : Mem w}
    {v : BitVec w} (fits : slot < 2 ^ w) (cell : m (BitVec.ofNat w slot) = some (.word v))
    (hx : v = 0 → SafeAtG U x m) (hy : v ≠ 0 → SafeAtG U y m) :
    SafeAtG U (BaselineAudit.iteCell slot x y) m := by
  intro tape c σ k out hm run
  unfold BaselineAudit.iteCell at run ⊢
  subst hm
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := c)
    0 7 fits cell
  have load := SafeAtG.loadControl (U := U) (dst := 0) (scratch := 7) fits cell
  cases run with
  | seqNormal r₁ r₂ =>
    obtain ⟨-, e⟩ := e1.deterministic r₁
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    refine .seqNormal (load _ _ _ _ _ rfl r₁) ?_
    cases r₂ with
    | iteZeroNormal test rx =>
      rw [r0] at test
      exact .iteZeroNormal (r0.trans test)
        (hx (by simpa using test) _ _ _ _ _ m1 rx)
    | iteZeroReturned test rx =>
      rw [r0] at test
      exact .iteZeroReturned (r0.trans test)
        (hx (by simpa using test) _ _ _ _ _ m1 rx)
    | iteNonzero test nz ry =>
      rw [r0] at test
      obtain rfl : v = _ := by simpa using test
      exact .iteNonzero r0 nz (hy nz _ _ _ _ _ m1 ry)
  | seqReturned r₁ => exact absurd (e1.deterministic r₁).2 (by simp)

private theorem Exec.seq_inv {tape : BitTape} {a d : Stmt} {σ : Store w} {c k : ℕ}
    {out : Outcome w} (run : Exec tape (.seq a d) σ c k out) :
    (∃ σb cb ka kb, Exec tape a σ c ka (.normal σb cb) ∧ Exec tape d σb cb kb out ∧
      k = ka + kb) ∨ (∃ r, Exec tape a σ c k (.returned r) ∧ out = .returned r) := by
  cases run with
  | seqNormal r₁ r₂ => exact .inl ⟨_, _, _, _, r₁, r₂, rfl⟩
  | seqReturned r₁ => exact .inr ⟨_, r₁, rfl⟩

private theorem Exec.seq_normal_inv {tape : BitTape} {a d : Stmt} {σ σ' : Store w} {c c' k : ℕ}
    (run : Exec tape (.seq a d) σ c k (.normal σ' c')) :
    ∃ σb cb ka kb, Exec tape a σ c ka (.normal σb cb) ∧ Exec tape d σb cb kb (.normal σ' c') ∧
      k = ka + kb := by
  rcases Exec.seq_inv run with h | ⟨_, _, h⟩
  · exact h
  · cases h

public theorem SafeAtG.whileCell {U : Catalogue w} {slot : ℕ} {body : Stmt}
    {Inv : Mem w → Prop} (fits : slot < 2 ^ w)
    (guard : ∀ m, Inv m → ∃ v, m (BitVec.ofNat w slot) = some (.word v))
    (post : ∀ m v, Inv m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      PostOn body m Inv)
    (safe : ∀ m v, Inv m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      SafeAtG U body m)
    {m : Mem w} (start : Inv m) : SafeAtG U (BaselineAudit.whileCell slot body) m := by
  have loop : ∀ {σ : Store w} {c k : ℕ} {out : Outcome w} (tape : BitTape),
      Exec tape (.loop 6 (.seq body (loadRankArcControl 6 7 slot))) σ c k out →
      Inv σ.memory → σ.reg 6 = σ.memory (BitVec.ofNat w slot) →
      ExecUG U tape (.loop 6 (.seq body (loadRankArcControl 6 7 slot))) σ c k out := by
    intro σ c k out tape run
    generalize hst : Stmt.loop 6 (.seq body (loadRankArcControl 6 7 slot)) = st at run
    induction run with
    | prim | primRead | ret | retInf | seqNormal | seqReturned | iteZeroNormal | iteZeroReturned
    | iteNonzero => cases hst
    | loopExit test =>
      cases hst
      intro _ _
      exact .loopExit test
    | @loopNormal t b σ σ₁ c c₁ k₁ k₂ out v test nz rb rl _ ihl =>
      cases hst
      intro inv hr
      have cellv : σ.memory (BitVec.ofNat w slot) = some (.word v) := hr ▸ test
      obtain ⟨σb, cb, _, _, rbody, rload, rfl⟩ := Exec.seq_normal_inv rb
      have invb := post _ _ inv cellv nz _ _ _ _ _ _ rfl rbody
      have eb := safe _ _ inv cellv nz _ _ _ _ _ rfl rbody
      obtain ⟨v', hv'⟩ := guard _ invb
      obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (σ := σb) (tape := tape)
        (cursor := cb) 6 7 fits hv'
      obtain ⟨-, e⟩ := e2.deterministic rload
      obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
      have el := SafeAtG.loadControl (U := U) (dst := 6) (scratch := 7) fits hv'
        _ _ _ _ _ rfl rload
      exact .loopNormal test nz (.seqNormal eb el)
        (ihl rfl (by rw [m2]; exact invb) (by rw [r6, m2, hv']))
    | @loopReturned t b σ c k r v test nz rb _ =>
      cases hst
      intro inv hr
      have cellv : σ.memory (BitVec.ofNat w slot) = some (.word v) := hr ▸ test
      rcases Exec.seq_inv rb with ⟨σb, cb, _, _, rbody, rload, _⟩ | ⟨r', rbody, hr'⟩
      · have invb := post _ _ inv cellv nz _ _ _ _ _ _ rfl rbody
        obtain ⟨v', hv'⟩ := guard _ invb
        obtain ⟨s2, e2, -, -, -⟩ := loadRankArcControl_exec (σ := σb) (tape := tape)
          (cursor := cb) 6 7 fits hv'
        exact absurd (e2.deterministic rload).2 (by simp)
      · cases hr'
        exact .loopReturned test nz (.seqReturned (safe _ _ inv cellv nz _ _ _ _ _ rfl rbody))
  intro tape c σ k out hm run
  unfold BaselineAudit.whileCell at run ⊢
  subst hm
  obtain ⟨v, hv⟩ := guard _ start
  obtain ⟨s1, e1, r6, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := c)
    6 7 fits hv
  cases run with
  | seqNormal r₁ r₂ =>
    obtain ⟨-, e⟩ := e1.deterministic r₁
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    exact .seqNormal (SafeAtG.loadControl (U := U) fits hv _ _ _ _ _ rfl r₁)
      (loop tape r₂ (by rw [m1]; exact start) (by rw [r6, m1, hv]))
  | seqReturned r₁ => exact absurd (e1.deterministic r₁).2 (by simp)

public theorem SafeAtG.whileCell_ghost {U : Catalogue w} {G : Type} {slot : ℕ} {body : Stmt}
    (Inv : G → Mem w → Prop) (μ Φ : G → ℕ) (fits : slot < 2 ^ w)
    (guard : ∀ g m, Inv g m → ∃ v, m (BitVec.ofNat w slot) = some (.word v))
    (step : ∀ g m v, Inv g m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      MemSpec body m (fun k m' ↦ ∃ g', Inv g' m' ∧ μ g' < μ g ∧ k + 4 + Φ g' ≤ Φ g))
    (safe : ∀ g m v, Inv g m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      SafeAtG U body m)
    {g : G} {m : Mem w} (start : Inv g m) : SafeAtG U (BaselineAudit.whileCell slot body) m :=
  SafeAtG.whileCell (Inv := fun m ↦ ∃ g, Inv g m) fits (fun m ⟨g, h⟩ ↦ guard g m h)
    (fun m v ⟨g, h⟩ cell nz ↦
      (PostOn.of_memSpec (step g m v h cell nz)).mono fun _ ⟨_, g', h', _⟩ ↦ ⟨g', h'⟩)
    (fun m v ⟨g, h⟩ cell nz ↦ safe g m v h cell nz) ⟨g, start⟩

public theorem safeAtG_storeWordDeref_bfs {n : ℕ} {v : NPVersion} {point : Spec.Input n}
    {m : Mem (wordWidth 96 n)} {src ptrSlot off p : ℕ} {x : BitVec (wordWidth 96 n)}
    (cell : m (BitVec.ofNat _ src) = some (.word x))
    (ptr : m (BitVec.ofNat _ ptrSlot) = some (.word (BitVec.ofNat _ p)))
    (srcFits : src < 2 ^ wordWidth 96 n) (ptrFits : ptrSlot < 2 ^ wordWidth 96 n)
    (offFits : off < 2 ^ wordWidth 96 n)
    (entry : BfsEntry v point (cellUpdate m (p + off) (.word x))) :
    SafeAtG (BaselineEntry v point) (.seq (storeWordDeref src ptrSlot off) bfs74) m :=
  SafeAtG.bind (storeWordDeref_spec cell ptr srcFits ptrFits offFits)
    (SafeAtG.of_realFree_memSpec rfl (storeWordDeref_spec cell ptr srcFits ptrFits offFits))
    fun _ m' ⟨_, hm'⟩ ↦ SafeAtG.unit fun _ hσ ↦ .bfs (by rw [hσ, hm']; exact entry)

@[expose] public def toyUnit : Stmt := .prim (.realConst 1 2)

@[expose] public def toyCat : Catalogue w := fun st _ ↦ st = toyUnit

public theorem toyUnit_postOn (m : Mem w) : PostOn toyUnit m (· = m) := by
  intro tape c σ k σ' c' hm run
  cases run with
  | prim _ step =>
    have single : (#[Instruction.realConst 1 2] : Program)[(σ.at 0).pc]? =
        some (.realConst 1 2) := rfl
    unfold machineStep at step
    rw [single] at step
    have := congrArg MachineState.memory (Action.next.inj step)
    simp only [setReg, Store.at] at this
    rw [← this, hm]
  | primRead _ step =>
    have single : (#[Instruction.realConst 1 2] : Program)[(σ.at 0).pc]? =
        some (.realConst 1 2) := rfl
    unfold machineStep at step
    rw [single] at step
    cases step

public theorem toy_safeAtG {m : Mem w} {x : BitVec w} (two : 2 < 2 ^ w)
    (cell : m (BitVec.ofNat w 0) = some (.word x)) :
    SafeAtG toyCat (.seq (copyWordCell 0 1) (.seq toyUnit (copyWordCell 1 2))) m :=
  SafeAtG.bind (copyWordCell_spec cell (by omega) (by omega))
    (SafeAtG.of_realFree_memSpec rfl (copyWordCell_spec cell (by omega) (by omega)))
    fun _ m₁ ⟨_, hm₁⟩ ↦ by
      subst hm₁
      exact SafeAtG.seq (SafeAtG.unit fun _ _ ↦ rfl) (toyUnit_postOn _) fun m₂ h ↦ by
        subst h
        exact SafeAtG.of_realFree_memSpec rfl
          (copyWordCell_spec (cellUpdate_same _ _ _) (by omega) (by omega))

@[expose] public def toyOuter : Stmt := .seq toyUnit (.prim (.store 0 1))

private theorem toyUnit_reg {tape : BitTape} {σ σ₁ : Store w} {c c₁ k : ℕ}
    (run : ExecUG toyCat tape toyUnit σ c k (.normal σ₁ c₁)) :
    σ₁.reg 1 = some (.real ((2 : ℚ) : ℝ)) := by
  have single : (#[Instruction.realConst 1 2] : Program)[(σ.at 0).pc]? =
      some (.realConst 1 2) := rfl
  cases run with
  | unit _ run =>
    cases run with
    | prim _ step =>
      unfold machineStep at step
      rw [single] at step
      have := congrArg MachineState.reg (Action.next.inj step)
      simp only [setReg, Store.at] at this
      rw [← this]
      simp
    | primRead _ step =>
      unfold machineStep at step
      rw [single] at step
      cases step
  | prim hf => exact absurd hf (by simp [Instruction.RealFree])
  | primRead hf => exact absurd hf (by simp [Instruction.RealFree])

private theorem store_not_read {a b : Register} {σ : Store w} {resume : Bool → MachineState w}
    (step : machineStep #[.store a b] (σ.at 0) = .readBit resume) : False := by
  have single : (#[Instruction.store a b] : Program)[(σ.at 0).pc]? = some (.store a b) := rfl
  unfold machineStep at step
  rw [single] at step
  dsimp only at step
  split at step <;> cases step

public theorem toyOuter_not_execUG {tape : BitTape} {σ : Store w} {c k : ℕ} {out : Outcome w} :
    ¬ ExecUG toyCat tape toyOuter σ c k out := by
  intro h
  cases h with
  | unit hu => cases hu
  | seqNormal h₁ h₂ =>
    have r1 := toyUnit_reg h₁
    cases h₂ with
    | unit hu => cases hu
    | prim _ _ glue =>
      obtain ⟨v, hv⟩ := glue
      rw [r1] at hv
      cases hv
    | primRead _ _ step => exact store_not_read step
  | seqReturned h₁ =>
    cases h₁ with
    | unit _ run => cases run

public theorem toyOuter_not_safeAtG (m : Mem w) : ¬ SafeAtG toyCat toyOuter m := by
  intro h
  let σ : Store w := ⟨fun r ↦ if r = 0 then some (.word 0) else none, m⟩
  let σ₁ : Store w := ⟨fun r ↦ if r = 1 then some (.real ((2 : ℚ) : ℝ)) else σ.reg r, m⟩
  let σ₂ : Store w := ⟨σ₁.reg, fun a ↦ if a = 0 then some (.real ((2 : ℚ) : ℝ)) else m a⟩
  have e₁ : Exec (fun _ ↦ false) toyUnit σ 0 1 (.normal σ₁ 0) := .prim trivial rfl
  have e₂ : Exec (fun _ ↦ false) (.prim (.store 0 1)) σ₁ 0 1 (.normal σ₂ 0) := .prim trivial rfl
  exact toyOuter_not_execUG (h _ _ σ _ _ rfl (.seqNormal e₁ e₂))

#print axioms SafeAtG.toSafeAt
#print axioms SafeAtG.unit
#print axioms PostOn.of_memSpec
#print axioms SafeAtG.seq
#print axioms SafeAtG.bind
#print axioms ExecUG.of_realFree_sub
#print axioms ExecUG.of_realFree_clean
#print axioms SafeAtG.of_realFree_erased
#print axioms SafeAtG.of_realFree_memSpec
#print axioms gSound
#print axioms SafeAtG.of_realFree_check
#print axioms SafeAtG.bernFamily
#print axioms SafeAtG.loadControl
#print axioms SafeAtG.iteCell
#print axioms SafeAtG.whileCell
#print axioms SafeAtG.whileCell_ghost
#print axioms safeAtG_storeWordDeref_bfs
#print axioms toy_safeAtG
#print axioms toyOuter_not_execUG
#print axioms toyOuter_not_safeAtG

end UDG.Ram
