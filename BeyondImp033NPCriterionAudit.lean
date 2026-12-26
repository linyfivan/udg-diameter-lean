module

public import RamStruct
public import StructuredRandomAudit
public import TapeAudit
public import Main74PrefixAudit
public import Imp13SetupAudit
public import Imp13PrefixAudit
public import BeyondImp033PrefixAudit
import all RealRam

namespace UDG.Ram

@[expose] public def Instruction.RealInert : Instruction → Bool
  | .realConst .. | .realBinary .. | .realUnary .. | .wordToReal .. | .realToWord .. => false
  | _ => true

@[expose] public def Instruction.RealFree : Instruction → Bool
  | .realConst .. | .realBinary .. | .realUnary .. | .wordToReal .. | .realToWord .. => false
  | .load .real _ _ => false
  | _ => true

public theorem Instruction.RealFree.inert {i : Instruction} (h : i.RealFree = true) :
    i.RealInert = true := by
  cases i <;> first | rfl | exact absurd h (by simp [Instruction.RealFree])

@[expose] public def Stmt.RealFree : Stmt → Bool
  | .prim i => i.RealFree
  | .ret _ | .retInf => true
  | .seq a b => a.RealFree && b.RealFree
  | .ite _ a b => a.RealFree && b.RealFree
  | .loop _ b => b.RealFree

public inductive Stmt.Over (U : Stmt → Prop) : Stmt → Prop
  | unit {st : Stmt} : U st → Stmt.Over U st
  | prim {i : Instruction} : i.RealFree = true → Stmt.Over U (.prim i)
  | ret {src : Register} : Stmt.Over U (.ret src)
  | retInf : Stmt.Over U .retInf
  | seq {a b : Stmt} : Stmt.Over U a → Stmt.Over U b → Stmt.Over U (.seq a b)
  | ite {t : Register} {a b : Stmt} : Stmt.Over U a → Stmt.Over U b → Stmt.Over U (.ite t a b)
  | loop {t : Register} {b : Stmt} : Stmt.Over U b → Stmt.Over U (.loop t b)

public theorem Stmt.over_of_realFree {U : Stmt → Prop} {st : Stmt} (h : st.RealFree = true) :
    Stmt.Over U st := by
  induction st with
  | prim i => exact .prim h
  | ret => exact .ret
  | retInf => exact .retInf
  | seq a b iha ihb =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at h
    exact .seq (iha h.1) (ihb h.2)
  | ite t a b iha ihb =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at h
    exact .ite (iha h.1) (ihb h.2)
  | loop t b ih => exact .loop (ih h)

public theorem Stmt.Over.mono {U V : Stmt → Prop} (sub : ∀ st, U st → V st) {st : Stmt}
    (h : Stmt.Over U st) : Stmt.Over V st := by
  induction h with
  | unit hu => exact .unit (sub _ hu)
  | prim hi => exact .prim hi
  | ret => exact .ret
  | retInf => exact .retInf
  | seq _ _ iha ihb => exact .seq iha ihb
  | ite _ _ iha ihb => exact .ite iha ihb
  | loop _ ih => exact .loop ih

public theorem Stmt.over_empty_iff {st : Stmt} :
    Stmt.Over (fun _ ↦ False) st ↔ st.RealFree = true := by
  refine ⟨fun h ↦ ?_, Stmt.over_of_realFree⟩
  induction h with
  | unit hu => exact hu.elim
  | prim hi => exact hi
  | ret => rfl
  | retInf => rfl
  | seq _ _ iha ihb => simp [Stmt.RealFree, iha, ihb]
  | ite _ _ iha ihb => simp [Stmt.RealFree, iha, ihb]
  | loop _ ih => simpa [Stmt.RealFree] using ih

deriving instance DecidableEq for WordBinaryOp, RealBinaryOp, RealUnaryOp, CellTag
deriving instance DecidableEq for Instruction
deriving instance DecidableEq for Stmt

@[expose] public def Stmt.overB (us : List Stmt) : Stmt → Bool
  | .prim i => i.RealFree || us.contains (.prim i)
  | .ret _ | .retInf => true
  | .seq a b => us.contains (.seq a b) || (Stmt.overB us a && Stmt.overB us b)
  | .ite t a b => us.contains (.ite t a b) || (Stmt.overB us a && Stmt.overB us b)
  | .loop t b => us.contains (.loop t b) || Stmt.overB us b

public theorem Stmt.over_of_overB {us : List Stmt} {st : Stmt} (h : st.overB us = true) :
    Stmt.Over (· ∈ us) st := by
  induction st with
  | prim i =>
    simp only [Stmt.overB, Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim .prim .unit
  | ret => exact .ret
  | retInf => exact .retInf
  | seq a b iha ihb =>
    simp only [Stmt.overB, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.elim .unit fun h ↦ .seq (iha h.1) (ihb h.2)
  | ite t a b iha ihb =>
    simp only [Stmt.overB, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h.elim .unit fun h ↦ .ite (iha h.1) (ihb h.2)
  | loop t b ih =>
    simp only [Stmt.overB, Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim .unit fun h ↦ .loop (ih h)

public theorem Stmt.overB_of_over {us : List Stmt} {st : Stmt} (h : Stmt.Over (· ∈ us) st) :
    st.overB us = true := by
  induction h with
  | unit hu =>
    rename_i st'
    cases st' <;> simp_all [Stmt.overB, List.contains_iff_mem]
  | prim hi => simp [Stmt.overB, hi]
  | ret => rfl
  | retInf => rfl
  | seq _ _ iha ihb => simp [Stmt.overB, iha, ihb]
  | ite _ _ iha ihb => simp [Stmt.overB, iha, ihb]
  | loop _ ih => simp [Stmt.overB, ih]

public theorem Stmt.overB_iff {us : List Stmt} {st : Stmt} :
    st.overB us = true ↔ Stmt.Over (· ∈ us) st :=
  ⟨Stmt.over_of_overB, Stmt.overB_of_over⟩

example : (Stmt.seq (.prim (.realBinary .mul 5 0 1))
    (.seq (.prim (.realBinary .div 5 5 2))
      (.seq (.prim (.realUnary .floor 5 5))
        (.seq (.prim (.realBinary .div 6 5 3))
          (.seq (.prim (.realUnary .floor 6 6))
            (.seq (.prim (.realBinary .mul 6 3 6))
              (.prim (.realBinary .sub 4 5 6)))))))).RealFree = false := by decide

example : (Stmt.loop 6 (.seq (.prim (.wordConst 7 3)) (.seq (.prim (.load .word 0 7))
    (.seq (.prim (.wordBinary .add 0 0 0)) (.prim (.store 7 0)))))).RealFree = true := by decide

public abbrev Catalogue (w : ℕ) := Stmt → Store w → Prop

public inductive ExecU {w : ℕ} (U : Catalogue w) (tape : BitTape) :
    Stmt → Store w → ℕ → ℕ → Outcome w → Prop
  | unit {st σ c k out} : U st σ → Exec tape st σ c k out → ExecU U tape st σ c k out
  | prim {i σ σ' c} : i.RealFree = true → i.IsStraight →
      machineStep #[i] (σ.at 0) = .next (σ'.at 1) →
      ExecU U tape (.prim i) σ c 1 (.normal σ' c)
  | primRead {i σ σ' c resume} : i.RealFree = true → i.IsStraight →
      machineStep #[i] (σ.at 0) = .readBit resume →
      resume (tape c) = σ'.at 1 → ExecU U tape (.prim i) σ c 1 (.normal σ' (c + 1))
  | ret {src σ c r} : machineStep #[.returnFinite src] (σ.at 0) = .ret r →
      ExecU U tape (.ret src) σ c 1 (.returned r)
  | retInf {σ c} : ExecU U tape .retInf σ c 1 (.returned ⊤)
  | seqNormal {a d σ σ₁ c c₁ k₁ k₂ out} : ExecU U tape a σ c k₁ (.normal σ₁ c₁) →
      ExecU U tape d σ₁ c₁ k₂ out → ExecU U tape (.seq a d) σ c (k₁ + k₂) out
  | seqReturned {a d σ c k r} : ExecU U tape a σ c k (.returned r) →
      ExecU U tape (.seq a d) σ c k (.returned r)
  | iteZeroNormal {t x y σ σ' c c' k} : σ.reg t = some (.word 0) →
      ExecU U tape x σ c k (.normal σ' c') → ExecU U tape (.ite t x y) σ c (k + 2) (.normal σ' c')
  | iteZeroReturned {t x y σ c k r} : σ.reg t = some (.word 0) →
      ExecU U tape x σ c k (.returned r) → ExecU U tape (.ite t x y) σ c (k + 1) (.returned r)
  | iteNonzero {t x y σ c k out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecU U tape y σ c k out → ExecU U tape (.ite t x y) σ c (k + 1) out
  | loopExit {t body σ c} : σ.reg t = some (.word 0) →
      ExecU U tape (.loop t body) σ c 1 (.normal σ c)
  | loopNormal {t body σ σ₁ c c₁ k₁ k₂ out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecU U tape body σ c k₁ (.normal σ₁ c₁) → ExecU U tape (.loop t body) σ₁ c₁ k₂ out →
      ExecU U tape (.loop t body) σ c (k₁ + 2 + k₂) out
  | loopReturned {t body σ c k r} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecU U tape body σ c k (.returned r) → ExecU U tape (.loop t body) σ c (k + 1) (.returned r)

namespace ExecU

variable {w : ℕ} {U V : Catalogue w} {tape : BitTape} {st : Stmt} {σ : Store w} {c k : ℕ}
  {out : Outcome w}

public theorem toExec (h : ExecU U tape st σ c k out) : Exec tape st σ c k out := by
  induction h with
  | unit _ run => exact run
  | prim _ straight step => exact .prim straight step
  | primRead _ straight step resumed => exact .primRead straight step resumed
  | ret step => exact .ret step
  | retInf => exact .retInf
  | seqNormal _ _ iha ihd => exact .seqNormal iha ihd
  | seqReturned _ iha => exact .seqReturned iha
  | iteZeroNormal test _ ih => exact .iteZeroNormal test ih
  | iteZeroReturned test _ ih => exact .iteZeroReturned test ih
  | iteNonzero test nz _ ih => exact .iteNonzero test nz ih
  | loopExit test => exact .loopExit test
  | loopNormal test nz _ _ ihb ihl => exact .loopNormal test nz ihb ihl
  | loopReturned test nz _ ih => exact .loopReturned test nz ih

public theorem mono (sub : ∀ st σ, U st σ → V st σ) (h : ExecU U tape st σ c k out) :
    ExecU V tape st σ c k out := by
  induction h with
  | unit hu run => exact .unit (sub _ _ hu) run
  | prim hi straight step => exact .prim hi straight step
  | primRead hi straight step resumed => exact .primRead hi straight step resumed
  | ret step => exact .ret step
  | retInf => exact .retInf
  | seqNormal _ _ iha ihd => exact .seqNormal iha ihd
  | seqReturned _ iha => exact .seqReturned iha
  | iteZeroNormal test _ ih => exact .iteZeroNormal test ih
  | iteZeroReturned test _ ih => exact .iteZeroReturned test ih
  | iteNonzero test nz _ ih => exact .iteNonzero test nz ih
  | loopExit test => exact .loopExit test
  | loopNormal test nz _ _ ihb ihl => exact .loopNormal test nz ihb ihl
  | loopReturned test nz _ ih => exact .loopReturned test nz ih

public theorem of_realFree (inert : st.RealFree = true) (run : Exec tape st σ c k out) :
    ExecU U tape st σ c k out := by
  induction run with
  | prim straight step => exact .prim inert straight step
  | primRead straight step resumed => exact .primRead inert straight step resumed
  | ret step => exact .ret step
  | retInf => exact .retInf
  | seqNormal _ _ iha ihd =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact .seqNormal (iha inert.1) (ihd inert.2)
  | seqReturned _ iha =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact .seqReturned (iha inert.1)
  | iteZeroNormal test _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact .iteZeroNormal test (ih inert.1)
  | iteZeroReturned test _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact .iteZeroReturned test (ih inert.1)
  | iteNonzero test nz _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact .iteNonzero test nz (ih inert.2)
  | loopExit test => exact .loopExit test
  | loopNormal test nz _ _ ihb ihl => exact .loopNormal test nz (ihb inert) (ihl inert)
  | loopReturned test nz _ ih => exact .loopReturned test nz (ih inert)

end ExecU

@[expose] public def NoPackingRel (K : ℕ)
    (U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)) (prog : Stmt) : Prop :=
  ∀ (n : ℕ) (point : Spec.Input n) (initial : MachineState (wordWidth K n)),
    initialState (wordWidth K n) point = some initial →
    ∀ (tape : BitTape) (k : ℕ) (out : Outcome (wordWidth K n)),
      Exec tape prog initial.store 0 k out → ExecU (U n point) tape prog initial.store 0 k out

public theorem NoPackingRel.iff_exists {K : ℕ}
    {U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)} {prog : Stmt} :
    NoPackingRel K U prog ↔
      ∀ (n : ℕ) (point : Spec.Input n) (initial : MachineState (wordWidth K n)),
        initialState (wordWidth K n) point = some initial →
        ∀ (tape : BitTape) (k : ℕ) (out : Outcome (wordWidth K n)),
          Exec tape prog initial.store 0 k out →
          ∃ k' out', ExecU (U n point) tape prog initial.store 0 k' out' := by
  constructor
  · intro h n point initial init tape k out run
    exact ⟨k, out, h n point initial init tape k out run⟩
  · intro h n point initial init tape k out run
    obtain ⟨k', out', runU⟩ := h n point initial init tape k out run
    obtain ⟨rfl, rfl⟩ := run.deterministic runU.toExec
    exact runU

@[expose] public def Store.Reals {w : ℕ} (σ : Store w) : Set ℝ :=
  {x | (∃ r, σ.reg r = some (.real x)) ∨ ∃ a, σ.memory a = some (.real x)}

private theorem evalWordBinary_word {w : ℕ} {op : WordBinaryOp} {a b v : Value w}
    (h : evalWordBinary op a b = some v) : ∃ u, v = .word u := by
  cases a <;> cases b <;> cases op <;>
    simp only [evalWordBinary, comparisonWord, Option.some.injEq, reduceCtorEq] at h <;>
    first
      | exact ⟨_, h.symm⟩
      | (split at h <;> first | exact ⟨_, (Option.some.inj h).symm⟩ | cases h)

private theorem evalWordNot_word {w : ℕ} {a v : Value w} (h : evalWordNot a = some v) :
    ∃ u, v = .word u := by
  cases a <;> simp only [evalWordNot, Option.some.injEq, reduceCtorEq] at h
  exact ⟨_, h.symm⟩

private theorem registerResult_next {w : ℕ} {s t : MachineState w} {dst : Register}
    {result : Option (Value w)} (h : registerResult s dst result = .next t) :
    ∃ v, result = some v ∧ setReg s dst v = t := by
  cases result with
  | none => simp [registerResult] at h
  | some v => exact ⟨v, rfl, by simpa [registerResult] using h⟩

private theorem reals_of_setReg {w : ℕ} {σ σ' : Store w} {dst : Register} {v : Value w}
    {A : Set ℝ} (h : setReg (σ.at 0) dst v = σ'.at 1) (old : σ.Reals ⊆ A)
    (hv : ∀ x, v = .real x → x ∈ A) : σ'.Reals ⊆ A := by
  simp only [setReg, Store.at, MachineState.mk.injEq] at h
  obtain ⟨-, hreg, hmem⟩ := h
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · have hr' : (if r = dst then some v else σ.reg r) = some (.real x) := by
      rw [← hreg] at hr
      exact hr
    split_ifs at hr' with e
    · exact hv x (Option.some.inj hr')
    · exact old (.inl ⟨r, hr'⟩)
  · rw [← hmem] at ha
    exact old (.inr ⟨a, ha⟩)

private theorem reals_of_same {w : ℕ} {σ σ' : Store w} (hreg : σ.reg = σ'.reg)
    (hmem : σ.memory = σ'.memory) : σ'.Reals ⊆ σ.Reals := by
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · exact .inl ⟨r, by rw [hreg]; exact hr⟩
  · exact .inr ⟨a, by rw [hmem]; exact ha⟩

public theorem reals_subset_of_inert_step {w : ℕ} {i : Instruction} {σ σ' : Store w}
    (inert : i.RealInert = true) (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) :
    σ'.Reals ⊆ σ.Reals := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  cases i <;> dsimp only at step
  case realConst | realBinary | realUnary | wordToReal | realToWord =>
    exact absurd inert (by simp [Instruction.RealInert])
  case wordConst dst value =>
    split at step
    · exact reals_of_setReg (Action.next.inj step) subset_rfl (fun x hx ↦ by cases hx)
    · cases step
  case wordBinary op dst x y =>
    obtain ⟨v, hres, hset⟩ := registerResult_next step
    have hw : ∃ u, v = .word u := by
      rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
        simp [Store.at, hx, hy] at hres
      exact evalWordBinary_word hres
    obtain ⟨u, rfl⟩ := hw
    exact reals_of_setReg hset subset_rfl (fun x hx ↦ by cases hx)
  case wordNot dst src =>
    obtain ⟨v, hres, hset⟩ := registerResult_next step
    have hw : ∃ u, v = .word u := by
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      exact evalWordNot_word hres
    obtain ⟨u, rfl⟩ := hw
    exact reals_of_setReg hset subset_rfl (fun x hx ↦ by cases hx)
  case load tag dst address =>
    split at step
    next a ha =>
      obtain ⟨v, hres, hset⟩ := registerResult_next step
      have hm : σ.memory a = some v := by
        rcases hma : σ.memory a with _ | u
        · simp [Store.at, hma] at hres
        · simp only [Store.at, hma, Option.filter_some] at hres
          split at hres
          · exact hres
          · cases hres
      exact reals_of_setReg hset subset_rfl (fun x hx ↦ .inr ⟨a, by rw [hm, hx]⟩)
    next => cases step
  case store address src =>
    split at step
    next a v ha hv =>
      simp only [Store.at, Action.next.injEq, MachineState.mk.injEq] at step
      obtain ⟨-, hreg, hmem⟩ := step
      rintro x (⟨r, hr⟩ | ⟨b, hb⟩)
      · rw [← hreg] at hr
        exact .inl ⟨r, hr⟩
      · have hb' : (if b = a then some v else σ.memory b) = some (.real x) := by
          rw [← hmem] at hb
          exact hb
        split_ifs at hb' with e
        · exact .inl ⟨src, by rw [← hb']; exact hv⟩
        · exact .inr ⟨b, hb'⟩
    next => cases step
  case jump target =>
    simp only [Store.at, Action.next.injEq, MachineState.mk.injEq] at step
    exact reals_of_same step.2.1 step.2.2
  case branch test ifZero ifNonzero =>
    split at step
    · simp only [Store.at, Action.next.injEq, MachineState.mk.injEq] at step
      exact reals_of_same step.2.1 step.2.2
    · cases step
  case readBit dst => cases step
  case returnFinite src => split at step <;> cases step
  case returnInfinity => cases step

public theorem reals_subset_of_read_step {w : ℕ} {i : Instruction} {σ σ' : Store w}
    {resume : Bool → MachineState w} {b : Bool}
    (step : machineStep #[i] (σ.at 0) = .readBit resume) (resumed : resume b = σ'.at 1) :
    σ'.Reals ⊆ σ.Reals := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  unfold machineStep at step
  rw [single] at step
  cases i with
  | readBit dst =>
    simp only [Action.readBit.injEq] at step
    subst step
    exact reals_of_setReg resumed subset_rfl (fun x hx ↦ by cases hx)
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

public theorem Exec.reals_subset_of_realFree {w : ℕ} {tape : BitTape} {st : Stmt}
    {σ σ' : Store w} {c c' k : ℕ} (inert : st.RealFree = true)
    (run : Exec tape st σ c k (.normal σ' c')) : σ'.Reals ⊆ σ.Reals := by
  generalize hout : Outcome.normal σ' c' = out at run
  induction run generalizing σ' c' with
  | prim straight step =>
    cases hout
    exact reals_subset_of_inert_step (Instruction.RealFree.inert inert) step
  | primRead straight step resumed =>
    cases hout
    exact reals_subset_of_read_step step resumed
  | ret => cases hout
  | retInf => cases hout
  | seqNormal _ _ iha ihd =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact (ihd inert.2 hout).trans (iha inert.1 rfl)
  | seqReturned => cases hout
  | iteZeroNormal test _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact ih inert.1 hout
  | iteZeroReturned => cases hout
  | iteNonzero test nz _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at inert
    exact ih inert.2 hout
  | loopExit test =>
    cases hout
    exact subset_rfl
  | loopNormal test nz _ _ ihb ihl => exact (ihl inert hout).trans (ihb inert rfl)
  | loopReturned => cases hout

public theorem ExecU.invariant {w : ℕ} {U : Catalogue w} {tape : BitTape} {A : Set ℝ}
    (units : ∀ st σ c k σ' c', U st σ → Exec tape st σ c k (.normal σ' c') →
      σ.Reals ⊆ A → σ'.Reals ⊆ A)
    {st : Stmt} {σ σ' : Store w} {c c' k : ℕ}
    (run : ExecU U tape st σ c k (.normal σ' c')) (start : σ.Reals ⊆ A) : σ'.Reals ⊆ A := by
  generalize hout : Outcome.normal σ' c' = out at run
  induction run generalizing σ' c' with
  | unit hu run =>
    cases hout
    exact units _ _ _ _ _ _ hu run start
  | prim inert straight step =>
    cases hout
    exact (reals_subset_of_inert_step (Instruction.RealFree.inert inert) step).trans start
  | primRead inert straight step resumed =>
    cases hout
    exact (reals_subset_of_read_step step resumed).trans start
  | ret => cases hout
  | retInf => cases hout
  | seqNormal _ _ iha ihd => exact ihd (iha start rfl) hout
  | seqReturned => cases hout
  | iteZeroNormal test _ ih => exact ih start hout
  | iteZeroReturned => cases hout
  | iteNonzero test nz _ ih => exact ih start hout
  | loopExit test =>
    cases hout
    exact start
  | loopNormal test nz _ _ ihb ihl => exact ihl (ihb start rfl) hout
  | loopReturned => cases hout

@[expose] public def realLeaves {n : ℕ} (C : Set ℚ) (w : ℕ) (point : Spec.Input n) : Set ℝ :=
  {x | ∃ v, x = (point v).1 ∨ x = (point v).2} ∪ {x | ∃ q ∈ C, x = (q : ℝ)} ∪
    {x | ∃ k : ℕ, k < 2 ^ w ∧ x = (k : ℝ)}

@[expose] public noncomputable def Adm (L : Set ℝ) : ℕ → Set ℝ
  | 0 => L
  | d + 1 => Adm L d ∪ Set.image2 (· + ·) (Adm L d) (Adm L d) ∪
      Set.image2 (· - ·) (Adm L d) (Adm L d) ∪ Set.image2 (· * ·) (Adm L d) (Adm L d) ∪
      Set.image2 (· / ·) (Adm L d) (Adm L d) ∪ (fun x : ℝ ↦ ((⌊x⌋ : ℤ) : ℝ)) '' Adm L d ∪
      Real.sqrt '' Adm L d

public theorem Adm.succ_subset (L : Set ℝ) (d : ℕ) : Adm L d ⊆ Adm L (d + 1) := by
  intro x hx
  simp only [Adm, Set.mem_union]
  exact .inl (.inl (.inl (.inl (.inl (.inl hx)))))

public theorem Adm.mono (L : Set ℝ) {d e : ℕ} (h : d ≤ e) : Adm L d ⊆ Adm L e := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (Adm.succ_subset L _)

public theorem adm_finite {L : Set ℝ} (fin : L.Finite) (d : ℕ) : (Adm L d).Finite := by
  induction d with
  | zero => exact fin
  | succ d ih =>
    simp only [Adm]
    exact ((((((ih.union (ih.image2 _ ih)).union (ih.image2 _ ih)).union (ih.image2 _ ih)).union
      (ih.image2 _ ih)).union (ih.image _)).union (ih.image _))

public theorem realLeaves_finite {n : ℕ} {C : Set ℚ} (fin : C.Finite) (w : ℕ)
    (point : Spec.Input n) : (realLeaves C w point).Finite := by
  refine (Set.Finite.union ?_ ?_).union ?_
  · refine ((Set.finite_range fun v ↦ (point v).1).union
      (Set.finite_range fun v ↦ (point v).2)).subset ?_
    rintro x ⟨v, h | h⟩
    · exact .inl ⟨v, h.symm⟩
    · exact .inr ⟨v, h.symm⟩
  · refine (fin.image fun q : ℚ ↦ (q : ℝ)).subset ?_
    rintro x ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · refine ((Set.finite_lt_nat (2 ^ w)).image fun k : ℕ ↦ (k : ℝ)).subset ?_
    rintro x ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

private theorem adm_of_leaf {L : Set ℝ} {x : ℝ} (h : x ∈ L) (d : ℕ) : x ∈ Adm L d :=
  Adm.mono L (Nat.zero_le d) h

public theorem Adm.add_mem {L : Set ℝ} {d : ℕ} {x y : ℝ} (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) :
    x + y ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inl (.inl (.inl (.inl (.inl (.inr ⟨x, hx, y, hy, rfl⟩)))))

public theorem Adm.sub_mem {L : Set ℝ} {d : ℕ} {x y : ℝ} (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) :
    x - y ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inl (.inl (.inl (.inl (.inr ⟨x, hx, y, hy, rfl⟩))))

public theorem Adm.mul_mem {L : Set ℝ} {d : ℕ} {x y : ℝ} (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) :
    x * y ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inl (.inl (.inl (.inr ⟨x, hx, y, hy, rfl⟩)))

public theorem Adm.div_mem {L : Set ℝ} {d : ℕ} {x y : ℝ} (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) :
    x / y ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inl (.inl (.inr ⟨x, hx, y, hy, rfl⟩))

public theorem Adm.floor_mem {L : Set ℝ} {d : ℕ} {x : ℝ} (hx : x ∈ Adm L d) :
    ((⌊x⌋ : ℤ) : ℝ) ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inl (.inr ⟨x, hx, rfl⟩)

public theorem Adm.sqrt_mem {L : Set ℝ} {d : ℕ} {x : ℝ} (hx : x ∈ Adm L d) :
    Real.sqrt x ∈ Adm L (d + 1) := by
  simp only [Adm, Set.mem_union]
  exact .inr ⟨x, hx, rfl⟩

private theorem evalRealBinary_adm {w : ℕ} {L : Set ℝ} {d : ℕ} {op : RealBinaryOp}
    {a b v : Value w} (h : evalRealBinary op a b = some v)
    (ha : ∀ x, a = .real x → x ∈ Adm L d) (hb : ∀ x, b = .real x → x ∈ Adm L d) :
    ∀ x, v = .real x → x ∈ Adm L (d + 1) := by
  rintro x rfl
  cases a <;> cases b
  case real.real l r =>
    have hl := ha l rfl
    have hr := hb r rfl
    cases op
    case add =>
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at h
      subst h; exact Adm.add_mem hl hr
    case sub =>
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at h
      subst h; exact Adm.sub_mem hl hr
    case mul =>
      simp only [evalRealBinary, Option.some.injEq, Value.real.injEq] at h
      subst h; exact Adm.mul_mem hl hr
    case div =>
      simp only [evalRealBinary] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Value.real.injEq] at h
        subst h; exact Adm.div_mem hl hr
    all_goals simp [evalRealBinary, comparisonWord] at h
  all_goals simp [evalRealBinary] at h

private theorem evalRealUnary_adm {w : ℕ} {L : Set ℝ} {d : ℕ} {op : RealUnaryOp}
    {a v : Value w} (h : evalRealUnary op a = some v) (ha : ∀ x, a = .real x → x ∈ Adm L d) :
    ∀ x, v = .real x → x ∈ Adm L (d + 1) := by
  rintro x rfl
  cases a
  case real l =>
    have hl := ha l rfl
    cases op
    case sqrt =>
      simp only [evalRealUnary] at h
      split at h
      · simp only [Option.some.injEq, Value.real.injEq] at h
        subst h; exact Adm.sqrt_mem hl
      · cases h
    case floor =>
      simp only [evalRealUnary, Option.some.injEq, Value.real.injEq] at h
      subst h; exact Adm.floor_mem hl
  all_goals simp [evalRealUnary] at h

public theorem reals_step_adm {w : ℕ} {L : Set ℝ} {d : ℕ} {i : Instruction} {σ σ' : Store w}
    (consts : ∀ dst q, i = .realConst dst q → ((q : ℚ) : ℝ) ∈ L)
    (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ L)
    (step : machineStep #[i] (σ.at 0) = .next (σ'.at 1)) (old : σ.Reals ⊆ Adm L d) :
    σ'.Reals ⊆ Adm L (d + 1) := by
  have old' : σ.Reals ⊆ Adm L (d + 1) := old.trans (Adm.succ_subset L d)
  by_cases inert : i.RealInert = true
  · exact (reals_subset_of_inert_step inert step).trans old'
  · have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
    unfold machineStep at step
    rw [single] at step
    cases i <;> dsimp only at step
    case realConst dst q =>
      exact reals_of_setReg (Action.next.inj step) old' (fun x hx ↦ by
        cases hx
        exact adm_of_leaf (consts dst q rfl) _)
    case realBinary op dst x y =>
      obtain ⟨v, hres, hset⟩ := registerResult_next step
      rcases hx : σ.reg x with _ | a <;> rcases hy : σ.reg y with _ | b <;>
        simp [Store.at, hx, hy] at hres
      exact reals_of_setReg hset old' (evalRealBinary_adm hres
        (fun z hz ↦ old (.inl ⟨x, by rw [hx, hz]⟩)) (fun z hz ↦ old (.inl ⟨y, by rw [hy, hz]⟩)))
    case realUnary op dst src =>
      obtain ⟨v, hres, hset⟩ := registerResult_next step
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      exact reals_of_setReg hset old'
        (evalRealUnary_adm hres (fun z hz ↦ old (.inl ⟨src, by rw [hs, hz]⟩)))
    case wordToReal dst src =>
      obtain ⟨v, hres, hset⟩ := registerResult_next step
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      cases a
      case real r => simp [evalWordToReal] at hres
      case word u =>
        simp only [evalWordToReal, Option.some.injEq] at hres
        subst hres
        exact reals_of_setReg hset old' (fun z hz ↦ by
          cases hz
          exact adm_of_leaf (words _ u.isLt) _)
    case realToWord dst src =>
      obtain ⟨v, hres, hset⟩ := registerResult_next step
      rcases hs : σ.reg src with _ | a <;> simp [Store.at, hs] at hres
      have hw : ∃ u, v = .word u := by
        cases a
        case word u => simp [evalRealToWord] at hres
        case real r =>
          simp only [evalRealToWord] at hres
          split at hres
          · exact ⟨_, (Option.some.inj hres).symm⟩
          · cases hres
      obtain ⟨u, rfl⟩ := hw
      exact reals_of_setReg hset old' (fun z hz ↦ by cases hz)
    all_goals exact absurd rfl inert

@[expose] public def RealsBounded (code : Program) (K D : ℕ) (C : Set ℚ) : Prop :=
  ∀ (n : ℕ) (point : Spec.Input n) (initial : MachineState (wordWidth K n)),
    initialState (wordWidth K n) point = some initial →
    ∀ (tape : BitTape) (t : ℕ) (s : MachineState (wordWidth K n)) (c : ℕ),
      Steps (machineStep code) tape initial 0 t s c →
      s.store.Reals ⊆ Adm (realLeaves C (wordWidth K n) point) D

public theorem initial_reals {n w : ℕ} {point : Spec.Input n} {initial : MachineState w}
    (C : Set ℚ) (init : initialState w point = some initial) :
    initial.store.Reals ⊆ Adm (realLeaves C w point) 0 := by
  unfold initialState at init
  split_ifs at init
  cases init
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · simp [MachineState.store] at hr
  · simp only [MachineState.store] at ha
    split_ifs at ha with h0 hi hpar
    all_goals first
      | (simp only [Option.some.injEq, Value.real.injEq] at ha
         first
           | exact .inl (.inl ⟨_, .inl ha.symm⟩)
           | exact .inl (.inl ⟨_, .inr ha.symm⟩))
      | simp at ha

@[expose] public def Instruction.straightB : Instruction → Bool
  | .jump _ | .branch .. | .returnFinite _ | .returnInfinity => false
  | _ => true

public theorem Instruction.straightB_iff (i : Instruction) :
    i.straightB = true ↔ i.IsStraight := by
  cases i <;> simp [Instruction.straightB, Instruction.IsStraight]

@[expose] public def Stmt.wellFormedB : Stmt → Bool
  | .prim i => i.straightB
  | .ret _ | .retInf => true
  | .seq a b => a.wellFormedB && b.wellFormedB
  | .ite _ a b => a.wellFormedB && b.wellFormedB
  | .loop _ b => b.wellFormedB

@[expose] public def Catalogue.ClosedIn {w : ℕ} (us : List Stmt) (U : Catalogue w) : Prop :=
  ∀ st σ, U st σ → st ∈ us

@[expose] public def GlueOperandsOK {w : ℕ} (i : Instruction) (σ : Store w) : Prop :=
  match i with
  | .store _ src => ∃ v, σ.reg src = some (.word v)
  | _ => True

public inductive ExecUG {w : ℕ} (U : Catalogue w) (tape : BitTape) :
    Stmt → Store w → ℕ → ℕ → Outcome w → Prop
  | unit {st σ c k out} : U st σ → Exec tape st σ c k out → ExecUG U tape st σ c k out
  | prim {i σ σ' c} : i.RealFree = true → i.IsStraight → GlueOperandsOK i σ →
      machineStep #[i] (σ.at 0) = .next (σ'.at 1) →
      ExecUG U tape (.prim i) σ c 1 (.normal σ' c)
  | primRead {i σ σ' c resume} : i.RealFree = true → i.IsStraight →
      machineStep #[i] (σ.at 0) = .readBit resume →
      resume (tape c) = σ'.at 1 → ExecUG U tape (.prim i) σ c 1 (.normal σ' (c + 1))
  | ret {src σ c r} : machineStep #[.returnFinite src] (σ.at 0) = .ret r →
      ExecUG U tape (.ret src) σ c 1 (.returned r)
  | retInf {σ c} : ExecUG U tape .retInf σ c 1 (.returned ⊤)
  | seqNormal {a d σ σ₁ c c₁ k₁ k₂ out} : ExecUG U tape a σ c k₁ (.normal σ₁ c₁) →
      ExecUG U tape d σ₁ c₁ k₂ out → ExecUG U tape (.seq a d) σ c (k₁ + k₂) out
  | seqReturned {a d σ c k r} : ExecUG U tape a σ c k (.returned r) →
      ExecUG U tape (.seq a d) σ c k (.returned r)
  | iteZeroNormal {t x y σ σ' c c' k} : σ.reg t = some (.word 0) →
      ExecUG U tape x σ c k (.normal σ' c') →
      ExecUG U tape (.ite t x y) σ c (k + 2) (.normal σ' c')
  | iteZeroReturned {t x y σ c k r} : σ.reg t = some (.word 0) →
      ExecUG U tape x σ c k (.returned r) →
      ExecUG U tape (.ite t x y) σ c (k + 1) (.returned r)
  | iteNonzero {t x y σ c k out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecUG U tape y σ c k out → ExecUG U tape (.ite t x y) σ c (k + 1) out
  | loopExit {t body σ c} : σ.reg t = some (.word 0) →
      ExecUG U tape (.loop t body) σ c 1 (.normal σ c)
  | loopNormal {t body σ σ₁ c c₁ k₁ k₂ out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecUG U tape body σ c k₁ (.normal σ₁ c₁) → ExecUG U tape (.loop t body) σ₁ c₁ k₂ out →
      ExecUG U tape (.loop t body) σ c (k₁ + 2 + k₂) out
  | loopReturned {t body σ c k r} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      ExecUG U tape body σ c k (.returned r) →
      ExecUG U tape (.loop t body) σ c (k + 1) (.returned r)

public theorem ExecUG.toExecU {w : ℕ} {U : Catalogue w} {tape : BitTape} {st : Stmt}
    {σ : Store w} {c k : ℕ} {out : Outcome w} (h : ExecUG U tape st σ c k out) :
    ExecU U tape st σ c k out := by
  induction h with
  | unit hu run => exact .unit hu run
  | prim hf hs _ hstep => exact .prim hf hs hstep
  | primRead hf hs hstep hres => exact .primRead hf hs hstep hres
  | ret hstep => exact .ret hstep
  | retInf => exact .retInf
  | seqNormal _ _ iha ihb => exact .seqNormal iha ihb
  | seqReturned _ iha => exact .seqReturned iha
  | iteZeroNormal ht _ ih => exact .iteZeroNormal ht ih
  | iteZeroReturned ht _ ih => exact .iteZeroReturned ht ih
  | iteNonzero ht hv _ ih => exact .iteNonzero ht hv ih
  | loopExit ht => exact .loopExit ht
  | loopNormal ht hv _ _ ihb ihl => exact .loopNormal ht hv ihb ihl
  | loopReturned ht hv _ ih => exact .loopReturned ht hv ih

@[expose] public def NPPrefixCover (K : ℕ)
    (U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)) (prog : Stmt) : Prop :=
  ∀ (n : ℕ) (point : Spec.Input n) (initial : MachineState (wordWidth K n)),
    initialState (wordWidth K n) point = some initial →
    ∀ (tape : BitTape) (m : ℕ) (s : MachineState (wordWidth K n)) (c : ℕ),
      Steps (machineStep prog.toProgram) tape initial 0 m s c →
      ∃ (tape' : BitTape) (k : ℕ) (r : ℕ∞),
        tape' ∈ Spec.prefixCylinder tape c ∧
        ExecUG (U n point) tape' prog initial.store 0 k (.returned r) ∧
        Steps (machineStep prog.toProgram) tape' initial 0 m s c

@[expose] public def NPAEReturns (K : ℕ)
    (U : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)) (prog : Stmt) : Prop :=
  ∀ (n : ℕ) (point : Spec.Input n) (initial : MachineState (wordWidth K n)),
    initialState (wordWidth K n) point = some initial →
    ∀ᵐ tape ∂Spec.fairTape, ∃ (k : ℕ) (r : ℕ∞),
      ExecUG (U n point) tape prog initial.store 0 k (.returned r)

public inductive NPVersion
  | baseline
  | imp31
  | imp33

@[expose] public def NPDelta : NPVersion → ℕ → ℕ
  | .baseline => BaselineAudit.delta74
  | .imp31 => ImproveAudit.p31Delta
  | .imp33 => BeyondImp033Param.p33Delta

@[expose] public def NPSetupDir {w : ℕ} : NPVersion → BaselineAudit.Mem w → ℕ → Prop
  | .baseline, m, n => BaselineAudit.SetupDir74 m n
  | .imp31, m, n => ImproveAudit.SetupDir31X m n
  | .imp33, m, n => BeyondImp033Prefix.SetupDir33X m n

@[expose, reducible] public noncomputable def NPCtx {n : ℕ} :
    NPVersion → Spec.Input n → BaselineAudit.StaticData74 n → BaselineAudit.Section74Context n
  | .baseline, point, L => BaselineAudit.main74Ctx point L
  | .imp31, point, L => ImproveAudit.main31Ctx point L
  | .imp33, point, L => BeyondImp033Prefix.main33Ctx point L

public theorem NPCtx_delta {n : ℕ} (v : NPVersion) (point : Spec.Input n)
    (L : BaselineAudit.StaticData74 n) : (NPCtx v point L).Δ = NPDelta v n := by
  cases v <;> rfl

public structure BaselineRelativeNP (K : ℕ) (us : List Stmt)
    (cat : ∀ n : ℕ, Spec.Input n → Catalogue (wordWidth K n)) (prog : Stmt) : Prop where
  wf : prog.wellFormedB = true
  overU : Stmt.Over (· ∈ us) prog
  closed : ∀ n (point : Spec.Input n), Catalogue.ClosedIn us (cat n point)
  cover : NPPrefixCover K cat prog

@[expose] public def SafeAt {w : ℕ} (U : Catalogue w) (st : Stmt) (m : BitVec w → Option (Value w)) :
    Prop :=
  ∀ (tape : BitTape) (c : ℕ) (σ : Store w) (k : ℕ) (out : Outcome w),
    σ.memory = m → Exec tape st σ c k out → ExecU U tape st σ c k out

public theorem SafeAt.of_realFree {w : ℕ} {U : Catalogue w} {st : Stmt}
    {m : BitVec w → Option (Value w)} (h : st.RealFree = true) : SafeAt U st m :=
  fun _ _ _ _ _ _ run ↦ ExecU.of_realFree h run

public theorem SafeAt.unit {w : ℕ} {U : Catalogue w} {st : Stmt}
    {m : BitVec w → Option (Value w)} (entry : ∀ σ : Store w, σ.memory = m → U st σ) :
    SafeAt U st m :=
  fun _ _ σ _ _ hm run ↦ .unit (entry σ hm) run

@[expose] public def RealsBoundedFin (code : Program) (K D : ℕ) (C : Set ℚ) : Prop :=
  C.Finite ∧ RealsBounded code K D C

#print axioms Instruction.straightB_iff
#print axioms ExecUG.toExecU
#print axioms NPCtx_delta
#print axioms Stmt.overB_iff
#print axioms SafeAt.of_realFree
#print axioms SafeAt.unit

#print axioms Stmt.over_of_realFree
#print axioms Stmt.over_of_overB
#print axioms ExecU.toExec
#print axioms ExecU.of_realFree
#print axioms NoPackingRel.iff_exists
#print axioms reals_subset_of_inert_step
#print axioms Exec.reals_subset_of_realFree
#print axioms ExecU.invariant
#print axioms reals_step_adm
#print axioms adm_finite
#print axioms realLeaves_finite
#print axioms initial_reals

end UDG.Ram
