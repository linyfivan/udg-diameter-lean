module

public import BeyondImp038TrieAudit
public import BeyondImp038OrMachineAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038Dyn
open BaselineAudit UDG.Ram BeyondImp038Trie

public inductive WordArg38
  | literal (v : ℕ)
  | field (i : ℕ)

@[expose] public def WordArg38.value (vals : ℕ → ℕ) : WordArg38 → ℕ
  | .literal v => v
  | .field i => vals i

public inductive TStmt38
  | prim (i : Instruction)
  | word (dst : Register) (a : WordArg38)
  | ret (src : Register)
  | retInf
  | seq (first second : TStmt38)
  | ite (test : Register) (ifZero ifNonzero : TStmt38)
  | loop (test : Register) (body : TStmt38)

@[expose] public def specialize38 (vals : ℕ → ℕ) : TStmt38 → Stmt
  | .prim i => .prim i
  | .word dst a => .prim (.wordConst dst (a.value vals))
  | .ret src => .ret src
  | .retInf => .retInf
  | .seq a d => .seq (specialize38 vals a) (specialize38 vals d)
  | .ite t x y => .ite t (specialize38 vals x) (specialize38 vals y)
  | .loop t body => .loop t (specialize38 vals body)

@[expose] public def fieldLoad38 (D : ℕ) (dst : Register) (i : ℕ) : Stmt :=
  .seq (.prim (.wordConst dst (D + i))) (.prim (.load .word dst dst))

@[expose] public def dynamic38 (D : ℕ) : TStmt38 → Stmt
  | .prim i => .prim i
  | .word dst (.literal v) => .prim (.wordConst dst v)
  | .word dst (.field i) => fieldLoad38 D dst i
  | .ret src => .ret src
  | .retInf => .retInf
  | .seq a d => .seq (dynamic38 D a) (dynamic38 D d)
  | .ite t x y => .ite t (dynamic38 D x) (dynamic38 D y)
  | .loop t body => .loop t (dynamic38 D body)

@[expose] public def TStmt38.fieldBound : TStmt38 → ℕ
  | .word _ (.field i) => i + 1
  | .seq a d => max a.fieldBound d.fieldBound
  | .ite _ a d => max a.fieldBound d.fieldBound
  | .loop _ body => body.fieldBound
  | _ => 0

section Region
variable {w : ℕ}

@[expose] public def erase38 (D d : ℕ) (m : Mem w) : Mem w :=
  fun a ↦ if D ≤ a.toNat ∧ a.toNat < D + d then none else m a

@[expose] public def overlay38 (D d : ℕ) (vals : ℕ → ℕ) (m : Mem w) : Mem w :=
  fun a ↦ if D ≤ a.toNat ∧ a.toNat < D + d then some (.word (BitVec.ofNat w (vals (a.toNat - D))))
    else m a

@[expose] public def Absent38 (D d : ℕ) (m : Mem w) : Prop :=
  ∀ i, i < d → m (BitVec.ofNat w (D + i)) = none

@[expose] public def Desc38 (D d : ℕ) (vals : ℕ → ℕ) (m : Mem w) : Prop :=
  ∀ i, i < d → Holds m (D + i) (vals i)

@[expose] public def AbsentBV38 (D d : ℕ) (m : Mem w) : Prop :=
  ∀ a : BitVec w, D ≤ a.toNat → a.toNat < D + d → m a = none

public theorem absentBV_of_absent {D d : ℕ} {m : Mem w} (h : Absent38 D d m) :
    AbsentBV38 D d m := fun a h1 h2 ↦ by
  have := h (a.toNat - D) (by omega)
  rwa [Nat.add_sub_cancel' h1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

public theorem absent_of_absentBV {D d : ℕ} {m : Mem w} (fit : D + d ≤ 2 ^ w)
    (h : AbsentBV38 D d m) : Absent38 D d m := fun i hi ↦
  h _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

public theorem erase38_absent {D d : ℕ} (fit : D + d ≤ 2 ^ w) (m : Mem w) :
    Absent38 D d (erase38 D d m) := fun i hi ↦ by
  simp only [erase38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show D + i < 2 ^ w by omega)]
  simp; omega

public theorem erase38_off {D d a : ℕ} (m : Mem w) (fa : a < 2 ^ w) (off : a < D ∨ D + d ≤ a) :
    erase38 D d m (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
  simp only [erase38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fa]
  split
  · omega
  · rfl

public theorem overlay38_off {D d a : ℕ} (vals : ℕ → ℕ) (m : Mem w) (fa : a < 2 ^ w)
    (off : a < D ∨ D + d ≤ a) :
    overlay38 D d vals m (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
  simp only [overlay38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fa]
  split
  · omega
  · rfl

public theorem overlay38_desc {D d : ℕ} (vals : ℕ → ℕ) (m : Mem w) (fit : D + d ≤ 2 ^ w) :
    Desc38 D d vals (overlay38 D d vals m) := fun i hi ↦ by
  simp only [Holds, overlay38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show D + i < 2 ^ w by omega)]
  split
  · simp
  · omega

public theorem overlay38_erase {D d : ℕ} {vals : ℕ → ℕ} {m : Mem w} (desc : Desc38 D d vals m) :
    overlay38 D d vals (erase38 D d m) = m := by
  funext a
  simp only [overlay38, erase38]
  split
  · rename_i h
    have := desc (a.toNat - D) (by omega)
    simp only [Holds] at this
    rw [Nat.add_sub_cancel' h.1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this.symm
  · rfl

public theorem Absent38.of_same {D d : ℕ} {m m' : Mem w} (h : Absent38 D d m)
    (same : ∀ i, i < d → m' (BitVec.ofNat w (D + i)) = m (BitVec.ofNat w (D + i))) :
    Absent38 D d m' := fun i hi ↦ (same i hi).trans (h i hi)

public theorem Absent38.of_only {D d : ℕ} {P : ℕ → Prop} {m m' : Mem w} (h : Absent38 D d m)
    (fit : D + d ≤ 2 ^ w) (fr : BeyondImp038OrMachine.Only P m m') (disj : ∀ i, i < d → ¬ P (D + i)) :
    Absent38 D d m' := h.of_same fun i hi ↦ fr _ (by omega) (disj i hi)

public theorem Absent38.of_frameOn {D d : ℕ} {W : ℕ → Prop} {m m' : Mem w} (h : Absent38 D d m)
    (fit : D + d ≤ 2 ^ w) (fr : FrameOn W m m') (disj : ∀ i, i < d → ¬ W (D + i)) :
    Absent38 D d m' := h.of_same fun i hi ↦ fr _ (by omega) (disj i hi)

public theorem Absent38.of_same_keeps {D d c₁ c₂ lo hi : ℕ} {m m' : Mem w} (h : Absent38 D d m)
    (fit : D + d ≤ 2 ^ w) (hs : Same 0 c₁ m m') (hk : Keeps c₂ lo hi m m')
    (disj : ∀ i, i < d → D + i < c₁ ∨ (c₂ ≤ D + i ∧ (D + i < lo ∨ hi ≤ D + i))) :
    Absent38 D d m' := h.of_same fun i hi' ↦ by
  rcases disj i hi' with h1 | ⟨h2, h3⟩
  · exact hs _ (by omega) (by omega) h1
  · exact hk _ (by omega) h2 h3

public theorem overlay38_frame {D d : ℕ} {vals : ℕ → ℕ} {m m₀ : Mem w}
    (desc : Desc38 D d vals m) {a : BitVec w} (h : m₀ a = erase38 D d m a) :
    overlay38 D d vals m₀ a = m a := by
  conv_rhs => rw [← overlay38_erase desc]
  simp only [overlay38]
  split
  · rfl
  · exact h

end Region

section Step
variable {w : ℕ}

@[expose] public def liftM38 (D d : ℕ) (vals : ℕ → ℕ) (s : MachineState w) : MachineState w :=
  { s with memory := overlay38 D d vals s.memory }

@[expose] public def lift38 (D d : ℕ) (vals : ℕ → ℕ) (σ : Store w) : Store w :=
  ⟨σ.reg, overlay38 D d vals σ.memory⟩

private theorem rr_lift {D d : ℕ} {vals : ℕ → ℕ} {s s' : MachineState w} {dst : Register}
    {r : Option (Value w)} (h : registerResult s dst r = .next s') :
    registerResult (liftM38 D d vals s) dst r = .next (liftM38 D d vals s') := by
  cases r with
  | none => simp [registerResult] at h
  | some v =>
    simp only [registerResult, Action.next.injEq] at h ⊢
    subst h; rfl

private theorem rr_mem {s s' : MachineState w} {dst : Register}
    {r : Option (Value w)} (h : registerResult s dst r = .next s') : s'.memory = s.memory := by
  cases r with
  | none => simp [registerResult] at h
  | some v =>
    simp only [registerResult, Action.next.injEq] at h
    subst h; rfl

public theorem step_lift {D d : ℕ} {vals : ℕ → ℕ} {i : Instruction} {s s' : MachineState w}
    (ab : AbsentBV38 D d s.memory) (ab' : AbsentBV38 D d s'.memory)
    (h : machineStep #[i] s = .next s') :
    machineStep #[i] (liftM38 D d vals s) = .next (liftM38 D d vals s') := by
  obtain ⟨pc, reg, mem⟩ := s
  rcases pc with _ | pc
  swap
  · simp [machineStep] at h
  have e : liftM38 D d vals ⟨0, reg, mem⟩ = ⟨0, reg, overlay38 D d vals mem⟩ := rfl
  cases i <;> rw [e] <;>
    simp only [machineStep, List.getElem?_toArray, List.getElem?_cons_zero] at h ⊢
  all_goals try first
    | exact rr_lift (s := ⟨0, reg, mem⟩) h
    | (simp only [Action.next.injEq] at h; subst h; rfl)
    | (simp at h; done)
  case wordConst dst c =>
    by_cases hc : c < 2 ^ w
    · simp only [hc, ite_true, Action.next.injEq] at h ⊢; subst h; rfl
    · simp [hc] at h
  case branch t z nz =>
    rcases hr : reg t with _ | ⟨b⟩ | ⟨x⟩ <;> simp only [hr] at h ⊢
    · simp at h
    · simp only [Action.next.injEq] at h; subst h; rfl
    · simp at h
  case returnFinite src =>
    rcases hr : reg src with _ | ⟨b⟩ | ⟨x⟩ <;> simp [hr] at h
  case load tag dst addr =>
    rcases hr : reg addr with _ | ⟨a⟩ | ⟨x⟩ <;> simp only [hr] at h ⊢
    · simp at h
    · by_cases ha : D ≤ a.toNat ∧ a.toNat < D + d
      · have h0 : mem a = none := ab a ha.1 ha.2
        simp [h0, registerResult] at h
      · have : overlay38 D d vals mem a = mem a := by simp [overlay38, ha]
        rw [this]
        exact rr_lift (s := ⟨0, reg, mem⟩) h
    · simp at h
  case store addr src =>
    rcases hr : reg addr with _ | ⟨a⟩ | ⟨x⟩ <;> rcases hs : reg src with _ | v <;>
      simp only [hr, hs] at h ⊢ <;> try (simp at h; done)
    simp only [Action.next.injEq] at h
    subst h
    have ha : ¬ (D ≤ a.toNat ∧ a.toNat < D + d) := fun ha ↦ by
      have := ab' a ha.1 ha.2
      simp at this
    simp only [liftM38, Action.next.injEq, MachineState.mk.injEq, true_and]
    funext i
    by_cases hi : i = a
    · subst hi; simp [overlay38, ha]
    · simp [overlay38, hi]

public theorem step_absent_back {i : Instruction} {s s' : MachineState w}
    (h : machineStep #[i] s = .next s') (a : BitVec w) (ha : s'.memory a = none) :
    s.memory a = none := by
  obtain ⟨pc, reg, mem⟩ := s
  rcases pc with _ | pc
  swap
  · simp [machineStep] at h
  cases i <;> simp only [machineStep, List.getElem?_toArray, List.getElem?_cons_zero] at h
  all_goals try first
    | (rw [← rr_mem h]; exact ha)
    | (simp only [Action.next.injEq] at h; subst h; exact ha)
    | (simp at h; done)
  case wordConst dst c =>
    by_cases hc : c < 2 ^ w
    · simp only [hc, ite_true, Action.next.injEq] at h; subst h; exact ha
    · simp [hc] at h
  case branch t z nz =>
    rcases hr : reg t with _ | ⟨b⟩ | ⟨x⟩ <;> simp only [hr] at h
    · simp at h
    · simp only [Action.next.injEq] at h; subst h; exact ha
    · simp at h
  case returnFinite src =>
    rcases hr : reg src with _ | ⟨b⟩ | ⟨x⟩ <;> simp [hr] at h
  case load tag dst addr =>
    rcases hr : reg addr with _ | ⟨b⟩ | ⟨x⟩ <;> simp only [hr] at h
    · simp at h
    · rw [← rr_mem h]; exact ha
    · simp at h
  case store addr src =>
    rcases hr : reg addr with _ | ⟨b⟩ | ⟨x⟩ <;> rcases hs : reg src with _ | v <;>
      simp only [hr, hs] at h <;> try (simp at h; done)
    simp only [Action.next.injEq] at h
    subst h
    by_cases hb : a = b
    · subst hb; simp at ha
    · simpa [hb] using ha

public theorem step_read_lift {D d : ℕ} {vals : ℕ → ℕ} {i : Instruction} {s : MachineState w}
    {resume : Bool → MachineState w} (h : machineStep #[i] s = .readBit resume) :
    machineStep #[i] (liftM38 D d vals s) = .readBit (fun x ↦ liftM38 D d vals (resume x)) ∧
      ∀ x, (resume x).memory = s.memory := by
  obtain ⟨pc, reg, mem⟩ := s
  rcases pc with _ | pc
  swap
  · simp [machineStep] at h
  have e : liftM38 D d vals ⟨0, reg, mem⟩ = ⟨0, reg, overlay38 D d vals mem⟩ := rfl
  cases i <;> rw [e] <;>
    simp only [machineStep, List.getElem?_toArray, List.getElem?_cons_zero] at h ⊢
  all_goals try first
    | (simp only [Action.readBit.injEq] at h; subst h; exact ⟨rfl, fun _ ↦ rfl⟩)
    | (simp [registerResult] at h; done)
  all_goals ((try simp only [registerResult] at h); (repeat' split at h) <;> simp at h)

public theorem wordConst_inv {dst : Register} {c : ℕ} {σ σ' : Store w}
    (h : machineStep #[.wordConst dst c] (σ.at 0) = .next (σ'.at 1)) :
    c < 2 ^ w ∧ σ' = σ.writeWord dst (BitVec.ofNat w c) := by
  by_cases hc : c < 2 ^ w
  · refine ⟨hc, ?_⟩
    obtain ⟨r', m'⟩ := σ'
    simp [machineStep, hc, setReg, Store.at] at h
    simp only [Store.writeWord, Store.mk.injEq]
    exact ⟨by funext r; rw [← h.1], h.2.symm⟩
  · simp [machineStep, Store.at, hc] at h

public theorem wordConst_not_read {dst : Register} {c : ℕ} {s : MachineState w}
    {resume : Bool → MachineState w} :
    machineStep #[.wordConst dst c] s ≠ .readBit resume := by
  obtain ⟨pc, reg, mem⟩ := s
  rcases pc with _ | pc
  · simp only [machineStep, List.getElem?_toArray, List.getElem?_cons_zero]
    split <;> simp
  · simp [machineStep]

end Step

section Sim
variable {w : ℕ}

public theorem exec_absent_back {tape : BitTape} {st : Stmt} {σ : Store w} {c k : ℕ}
    {out : Outcome w} (h : Exec tape st σ c k out) :
    ∀ σ' c', out = .normal σ' c' → ∀ a, σ'.memory a = none → σ.memory a = none := by
  induction h with
  | prim _ hs =>
    intro σ' c' ho a ha
    cases ho
    exact step_absent_back hs a ha
  | @primRead i σ σ₁ c resume _ hs hr =>
    intro σ' c' ho a ha
    cases ho
    have hm := (step_read_lift (D := 0) (d := 0) (vals := id) hs).2 (tape c)
    rw [hr] at hm
    have hm' : σ₁.memory = σ.memory := hm
    rw [← hm']; exact ha
  | ret | retInf | seqReturned | iteZeroReturned | loopReturned => intro _ _ ho; cases ho
  | seqNormal _ _ ih1 ih2 => exact fun σ' c' ho a ha ↦ ih1 _ _ rfl a (ih2 σ' c' ho a ha)
  | iteZeroNormal _ _ ih => exact ih
  | iteNonzero _ _ _ ih => exact ih
  | loopExit => intro σ' c' ho a ha; cases ho; exact ha
  | loopNormal _ _ _ _ ih1 ih2 => exact fun σ' c' ho a ha ↦ ih1 _ _ rfl a (ih2 σ' c' ho a ha)

private theorem absentBV_back {tape : BitTape} {st : Stmt} {σ σ' : Store w} {c c' k : ℕ}
    {D d : ℕ} (h : Exec tape st σ c k (.normal σ' c')) (ab : AbsentBV38 D d σ'.memory) :
    AbsentBV38 D d σ.memory := fun a h1 h2 ↦ exec_absent_back h σ' c' rfl a (ab a h1 h2)

public theorem exec_sim {D d : ℕ} {vals : ℕ → ℕ} (fit : D + d ≤ 2 ^ w) {tape : BitTape}
    {st : Stmt} {σ : Store w} {c k : ℕ} {out : Outcome w} (h : Exec tape st σ c k out) :
    ∀ T : TStmt38, specialize38 vals T = st → T.fieldBound ≤ d → AbsentBV38 D d σ.memory →
      ∀ σ' c', out = .normal σ' c' → AbsentBV38 D d σ'.memory →
      ∃ k', Exec tape (dynamic38 D T) (lift38 D d vals σ) c k'
          (.normal (lift38 D d vals σ') c') ∧ k ≤ k' ∧ k' ≤ 2 * k := by
  induction h with
  | @prim i σ σ₁ c hstr hs =>
    intro T hT hb ab σ' c' ho ab'
    cases ho
    cases T with
    | prim i₀ =>
      simp only [specialize38, Stmt.prim.injEq] at hT
      subst hT
      exact ⟨1, Exec.prim hstr (step_lift (s := σ.at 0) (s' := σ₁.at 1) ab ab' hs), le_rfl,
        by omega⟩
    | word dst a =>
      simp only [specialize38, Stmt.prim.injEq] at hT
      subst hT
      cases a with
      | literal v =>
        exact ⟨1, Exec.prim hstr (step_lift (s := σ.at 0) (s' := σ₁.at 1) ab ab' hs), le_rfl,
          by omega⟩
      | field j =>
        obtain ⟨hv, rfl⟩ := wordConst_inv hs
        simp only [TStmt38.fieldBound] at hb
        have fj : D + j < 2 ^ w := by omega
        have e1 := Exec.wordConst (σ := lift38 D d vals σ) (tape := tape) (cursor := c) dst fj
        have e2 := Exec.loadWord (σ := (lift38 D d vals σ).writeWord dst (BitVec.ofNat w (D + j)))
          (tape := tape) (cursor := c) dst dst (addr := BitVec.ofNat w (D + j))
          (v := BitVec.ofNat w (vals j)) (by simp) (by
            simp only [Store.writeWord_memory, lift38]
            exact overlay38_desc vals σ.memory fit j (by omega))
        refine ⟨1 + 1, ?_, by omega, by omega⟩
        have := Exec.seqNormal e1 e2
        rw [Store.writeWord_twice] at this
        exact this
    | ret | retInf | seq | ite | loop => simp [specialize38] at hT
  | @primRead i σ σ₁ c resume hstr hs hr =>
    intro T hT hb ab σ' c' ho ab'
    cases ho
    have key : ∀ i₀, i₀ = i → ∃ k', Exec tape (.prim i₀) (lift38 D d vals σ) c k'
        (.normal (lift38 D d vals σ₁) (c + 1)) ∧ 1 ≤ k' ∧ k' ≤ 2 * 1 := by
      rintro i₀ rfl
      refine ⟨1, Exec.primRead hstr (step_read_lift (s := σ.at 0) hs).1 ?_, le_rfl, by omega⟩
      simp only [hr]; rfl
    cases T with
    | prim i₀ =>
      simp only [specialize38, Stmt.prim.injEq] at hT
      exact key i₀ hT
    | word dst a =>
      simp only [specialize38, Stmt.prim.injEq] at hT
      subst hT
      exact absurd hs wordConst_not_read
    | ret | retInf | seq | ite | loop => simp [specialize38] at hT
  | ret | retInf | seqReturned | iteZeroReturned | loopReturned =>
    intro _ _ _ _ _ _ ho; cases ho
  | @seqNormal a d σ σ₁ c c₁ k₁ k₂ out e1 e2 ih1 ih2 =>
    intro T hT hb ab σ' c' ho ab'
    cases T with
    | seq a' d' =>
      simp only [specialize38, Stmt.seq.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp only [TStmt38.fieldBound] at hb
      subst ho
      have ab1 := absentBV_back e2 ab'
      obtain ⟨k₁', r1, l1, u1⟩ := ih1 a' rfl (by omega) ab σ₁ c₁ rfl ab1
      obtain ⟨k₂', r2, l2, u2⟩ := ih2 d' rfl (by omega) ab1 σ' c' rfl ab'
      exact ⟨k₁' + k₂', Exec.seqNormal r1 r2, by omega, by omega⟩
    | prim | word | ret | retInf | ite | loop => simp [specialize38] at hT
  | @iteZeroNormal t x y σ σ₁ c c₁ k hr e ih =>
    intro T hT hb ab σ' c' ho ab'
    cases ho
    cases T with
    | ite t' x' y' =>
      simp only [specialize38, Stmt.ite.injEq] at hT
      obtain ⟨rfl, rfl, rfl⟩ := hT
      simp only [TStmt38.fieldBound] at hb
      obtain ⟨k', r, l, u⟩ := ih x' rfl (by omega) ab σ₁ c₁ rfl ab'
      exact ⟨k' + 2, Exec.iteZeroNormal hr r, by omega, by omega⟩
    | prim | word | ret | retInf | seq | loop => simp [specialize38] at hT
  | @iteNonzero t x y σ c k out v hr hv e ih =>
    intro T hT hb ab σ' c' ho ab'
    cases T with
    | ite t' x' y' =>
      simp only [specialize38, Stmt.ite.injEq] at hT
      obtain ⟨rfl, rfl, rfl⟩ := hT
      simp only [TStmt38.fieldBound] at hb
      obtain ⟨k', r, l, u⟩ := ih y' rfl (by omega) ab σ' c' ho ab'
      exact ⟨k' + 1, Exec.iteNonzero hr hv r, by omega, by omega⟩
    | prim | word | ret | retInf | seq | loop => simp [specialize38] at hT
  | @loopExit t body σ c hr =>
    intro T hT hb ab σ' c' ho ab'
    cases ho
    cases T with
    | loop t' b' =>
      simp only [specialize38, Stmt.loop.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      exact ⟨1, Exec.loopExit hr, le_rfl, by omega⟩
    | prim | word | ret | retInf | seq | ite => simp [specialize38] at hT
  | @loopNormal t body σ σ₁ c c₁ k₁ k₂ out v hr hv e1 e2 ih1 ih2 =>
    intro T hT hb ab σ' c' ho ab'
    subst ho
    have ab1 := absentBV_back e2 ab'
    cases T with
    | loop t' b' =>
      have hT' := hT
      simp only [specialize38, Stmt.loop.injEq] at hT'
      obtain ⟨rfl, rfl⟩ := hT'
      simp only [TStmt38.fieldBound] at hb
      obtain ⟨k₁', r1, l1, u1⟩ := ih1 b' rfl hb ab σ₁ c₁ rfl ab1
      obtain ⟨k₂', r2, l2, u2⟩ := ih2 (.loop t' b') hT hb ab1 σ' c' rfl ab'
      exact ⟨k₁' + 2 + k₂', Exec.loopNormal hr hv r1 r2, by omega, by omega⟩
    | prim | word | ret | retInf | seq | ite => simp [specialize38] at hT

end Sim

section Generic
variable {w : ℕ}

public theorem dynamic38_memSpec {D d : ℕ} {vals : ℕ → ℕ} {T : TStmt38} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (fit : D + d ≤ 2 ^ w) (hb : T.fieldBound ≤ d)
    (desc : Desc38 D d vals m)
    (hs : MemSpec (specialize38 vals T) (erase38 D d m) fun k m₀ ↦ Q k m₀ ∧ Absent38 D d m₀) :
    MemSpec (dynamic38 D T) m fun k' m' ↦ ∃ k m₀, Q k m₀ ∧ Absent38 D d m₀ ∧
      m' = overlay38 D d vals m₀ ∧ k ≤ k' ∧ k' ≤ 2 * k := by
  intro tape cursor σ hσ
  obtain ⟨k, out, e, q, ab'⟩ := hs tape cursor ⟨σ.reg, erase38 D d m⟩ rfl
  obtain ⟨k', e', l, u⟩ := exec_sim fit e T rfl hb (absentBV_of_absent (erase38_absent fit m))
    out cursor rfl (absentBV_of_absent ab')
  have hl : lift38 D d vals ⟨σ.reg, erase38 D d m⟩ = σ := by
    obtain ⟨r, mm⟩ := σ
    simp only at hσ
    subst hσ
    simp only [lift38, overlay38_erase desc]
  rw [hl] at e'
  exact ⟨k', lift38 D d vals out, e', k, out.memory, q, ab', rfl, l, u⟩

public theorem same_overlay38 {D d lo hi : ℕ} {vals : ℕ → ℕ} {m m₀ : Mem w}
    (desc : Desc38 D d vals m) (h : Same lo hi (erase38 D d m) m₀) :
    Same lo hi m (overlay38 D d vals m₀) :=
  fun i fi l u ↦ overlay38_frame desc (h i fi l u)

public theorem keeps_overlay38 {D d c lo hi : ℕ} {vals : ℕ → ℕ} {m m₀ : Mem w}
    (desc : Desc38 D d vals m) (h : Keeps c lo hi (erase38 D d m) m₀) :
    Keeps c lo hi m (overlay38 D d vals m₀) :=
  fun i fi ci wi ↦ overlay38_frame desc (h i fi ci wi)

public theorem only_overlay38 {D d : ℕ} {P : ℕ → Prop} {vals : ℕ → ℕ} {m m₀ : Mem w}
    (desc : Desc38 D d vals m) (h : BeyondImp038OrMachine.Only P (erase38 D d m) m₀) :
    BeyondImp038OrMachine.Only P m (overlay38 D d vals m₀) :=
  fun i fi pi ↦ overlay38_frame desc (h i fi pi)

public theorem holds_overlay38 {D d a v : ℕ} {vals : ℕ → ℕ} {m₀ : Mem w} (h : Holds m₀ a v)
    (fa : a < 2 ^ w) (off : a < D ∨ D + d ≤ a) : Holds (overlay38 D d vals m₀) a v := by
  simp only [Holds, overlay38_off vals m₀ fa off]; exact h

public theorem holds_erase38 {D d a v : ℕ} {m : Mem w} (h : Holds m a v)
    (fa : a < 2 ^ w) (off : a < D ∨ D + d ≤ a) : Holds (erase38 D d m) a v := by
  simp only [Holds, erase38_off m fa off]; exact h

public theorem dynamic38_realFree_eq (D : ℕ) (vals : ℕ → ℕ) (T : TStmt38) :
    (dynamic38 D T).RealFree = (specialize38 vals T).RealFree := by
  induction T with
  | prim | ret | retInf => rfl
  | word dst a => cases a <;> rfl
  | seq a d iha ihd => simp only [dynamic38, specialize38, Stmt.RealFree, iha, ihd]
  | ite t x y ihx ihy => simp only [dynamic38, specialize38, Stmt.RealFree, ihx, ihy]
  | loop t body ih => simp only [dynamic38, specialize38, Stmt.RealFree, ih]

public theorem dynamic38_safe {D : ℕ} {vals : ℕ → ℕ} {T : TStmt38} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (U : Catalogue w) (hf : (specialize38 vals T).RealFree = true)
    (hs : MemSpec (dynamic38 D T) m Q) : SafeAtG U (dynamic38 D T) m :=
  SafeAtG.of_realFree_memSpec (by rw [dynamic38_realFree_eq D vals]; exact hf) hs

end Generic

@[expose] public def trieVals38 (b base C : ℕ) : ℕ → ℕ
  | 0 => b
  | 1 => base
  | 2 => base + 1
  | 3 => base + 2
  | 4 => base + 3
  | 5 => base + 4
  | j + 6 => C + j

@[expose] public def cF (i : ℕ) : WordArg38 := .field (i + 6)

@[expose] public def loadT (dst scratch : Register) (a : WordArg38) : TStmt38 :=
  .seq (.word scratch a) (.prim (.load .word dst scratch))

@[expose] public def storeT (src scratch : Register) (a : WordArg38) : TStmt38 :=
  .seq (.word scratch a) (.prim (.store scratch src))

@[expose] public def copyWordCellT (src dst : WordArg38) : TStmt38 :=
  .seq (loadT 0 7 src) (storeT 0 7 dst)

@[expose] public def storeConstCellT (k dst : WordArg38) : TStmt38 :=
  .seq (.word 0 k) (storeT 0 7 dst)

@[expose] public def derefWordCellT (ptr : WordArg38) (off : ℕ) (dst : WordArg38) : TStmt38 :=
  .seq (loadT 1 7 ptr)
    (.seq (.prim (.wordConst 2 off))
      (.seq (.prim (.wordBinary .add 1 1 2))
        (.seq (.prim (.load .word 0 1)) (storeT 0 7 dst))))

@[expose] public def storeWordDerefT (src ptr : WordArg38) (off : ℕ) : TStmt38 :=
  .seq (loadT 0 7 src)
    (.seq (loadT 1 7 ptr)
      (.seq (.prim (.wordConst 2 off)) (.seq (.prim (.wordBinary .add 1 1 2)) (.prim (.store 1 0)))))

@[expose] public def addConstCellT (dst a : WordArg38) (k : ℕ) : TStmt38 :=
  .seq (loadT 0 7 a)
    (.seq (.prim (.wordConst 1 k)) (.seq (.prim (.wordBinary .add 0 0 1)) (storeT 0 7 dst)))

@[expose] public def subConstCellT (dst a : WordArg38) (k : ℕ) : TStmt38 :=
  .seq (loadT 0 7 a)
    (.seq (.prim (.wordConst 1 k)) (.seq (.prim (.wordBinary .sub 0 0 1)) (storeT 0 7 dst)))

@[expose] public def wordOpCellsT (op : WordBinaryOp) (dst a b : WordArg38) : TStmt38 :=
  .seq (loadT 0 7 a)
    (.seq (loadT 1 7 b) (.seq (.prim (.wordBinary op 0 0 1)) (storeT 0 7 dst)))

@[expose] public def iteCellT (slot : WordArg38) (x y : TStmt38) : TStmt38 :=
  .seq (loadT 0 7 slot) (.ite 0 x y)

@[expose] public def whileCellT (slot : WordArg38) (body : TStmt38) : TStmt38 :=
  .seq (loadT 6 7 slot) (.loop 6 (.seq body (loadT 6 7 slot)))

@[expose] public def trieAllocT : TStmt38 :=
  .seq (copyWordCellT (cF 7) (cF 10))
  (.seq (storeWordDerefT (cF 15) (cF 10) 0)
  (.seq (storeWordDerefT (cF 15) (cF 10) 1)
  (.seq (storeWordDerefT (cF 15) (cF 10) 2)
  (.seq (storeWordDerefT (cF 15) (cF 10) 3)
  (.seq (addConstCellT (cF 7) (cF 7) 4)
    (storeWordDerefT (cF 10) (cF 12) 0))))))

@[expose] public def trieStepT : TStmt38 :=
  .seq (wordOpCellsT .rem (cF 11) (cF 8) (cF 14))
  (.seq (wordOpCellsT .div (cF 8) (cF 8) (cF 14))
  (.seq (wordOpCellsT .add (cF 12) (cF 10) (cF 11))
  (.seq (derefWordCellT (cF 12) 0 (cF 13))
  (.seq (iteCellT (cF 13) trieAllocT (copyWordCellT (cF 13) (cF 10)))
    (subConstCellT (cF 9) (cF 9) 1)))))

@[expose] public def trieFieldT (t : ℕ) : TStmt38 :=
  .seq (copyWordCellT (cF t) (cF 8))
  (.seq (storeConstCellT (.field 0) (cF 9)) (whileCellT (cF 9) trieStepT))

@[expose] public def trieLookupOrInsertT : TStmt38 :=
  .seq (storeConstCellT (.literal 2) (cF 14))
  (.seq (storeConstCellT (.literal 0) (cF 15))
  (.seq (storeConstCellT (.literal 1) (cF 16))
  (.seq (storeConstCellT (.field 1) (cF 10))
  (.seq (trieFieldT 0)
  (.seq (trieFieldT 1)
  (.seq (trieFieldT 2)
  (.seq (trieFieldT 3)
  (.seq (derefWordCellT (cF 10) 2 (cF 5))
    (iteCellT (cF 5)
      (.seq (storeWordDerefT (cF 16) (cF 10) 2)
        (.seq (storeWordDerefT (cF 4) (cF 10) 3) (copyWordCellT (cF 4) (cF 6))))
      (derefWordCellT (cF 10) 3 (cF 6)))))))))))

@[expose] public def trieInitT : TStmt38 :=
  .seq (storeConstCellT (.literal 0) (.field 1))
  (.seq (storeConstCellT (.literal 0) (.field 2))
  (.seq (storeConstCellT (.literal 0) (.field 3))
  (.seq (storeConstCellT (.literal 0) (.field 4)) (storeConstCellT (.field 5) (cF 7)))))

public theorem specialize_trieLookupOrInsertT (b base C : ℕ) :
    specialize38 (trieVals38 b base C) trieLookupOrInsertT = trieLookupOrInsert b base C := rfl

public theorem specialize_trieInitT (b base C : ℕ) :
    specialize38 (trieVals38 b base C) trieInitT = trieInit base C := rfl

public theorem trieLookupOrInsertT_fieldBound : trieLookupOrInsertT.fieldBound = 23 := rfl

public theorem trieInitT_fieldBound : trieInitT.fieldBound = 14 := rfl

@[expose] public def trieLookupOrInsertDyn38 (D : ℕ) : Stmt := dynamic38 D trieLookupOrInsertT

@[expose] public def trieInitDyn38 (D : ℕ) : Stmt := dynamic38 D trieInitT

section TrieDyn
variable {w : ℕ}

public theorem trieLookupOrInsertDyn38_spec {b base C cnt cap pv D : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key}
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 * cap ≤ D)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsertDyn38 D) m fun c m' ↦ ∃ cnt',
      Holds m' (C + 5) (if (F k).isSome then 1 else 0) ∧
      Holds m' (C + 6) ((F k).getD pv) ∧
      TrieRep b base C m' (Function.update F k (some ((F k).getD pv))) cnt' ∧
      cnt ≤ cnt' ∧ cnt' ≤ cnt + 4 * b ∧ ((F k).isSome → cnt' = cnt) ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧
      Desc38 D 23 (trieVals38 b base C) m' ∧
      c ≤ 2 * (348 * b + 81) := by
  have rep' : TrieRep b base C (erase38 D 23 m) F cnt :=
    rep.congr (erase38_off m (by omega) (by omega))
      fun a h1 h2 ↦ erase38_off m (by omega) (by omega)
  have hs := trieLookupOrInsert_spec rep' lay capOK capFit bw hk hpv
    (holds_erase38 k1 (by omega) (by omega)) (holds_erase38 k2 (by omega) (by omega))
    (holds_erase38 k3 (by omega) (by omega)) (holds_erase38 k4 (by omega) (by omega))
    (holds_erase38 pvCell (by omega) (by omega))
  rw [← specialize_trieLookupOrInsertT] at hs
  refine MemSpec.mono (dynamic38_memSpec fitD (by rw [trieLookupOrInsertT_fieldBound]) desc
    (MemSpec.mono hs fun c m₀ q ↦ ⟨q, by
      obtain ⟨cnt', -, -, -, -, hhi, -, hsame, hkeep, -⟩ := q
      exact (erase38_absent fitD m).of_same_keeps fitD hsame hkeep fun i hi ↦ by omega⟩)) ?_
  rintro c' m' ⟨c, m₀, ⟨cnt', h5, h6, hr, hlo, hhi, hhit, hsame, hkeep, hc⟩, -, rfl, -, hc'⟩
  refine ⟨cnt', holds_overlay38 h5 (by omega) (by omega), holds_overlay38 h6 (by omega) (by omega),
    hr.congr (overlay38_off _ _ (by omega) (by omega))
      (fun a h1 h2 ↦ overlay38_off _ _ (by omega) (by omega)),
    hlo, hhi, hhit, same_overlay38 desc hsame, keeps_overlay38 desc hkeep,
    overlay38_desc _ _ fitD, by omega⟩

public theorem trieLookupOrInsertDyn38_hit {b base C cnt cap pv v D : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (hF : F k = some v)
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 * cap ≤ D)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsertDyn38 D) m fun c m' ↦
      Holds m' (C + 5) 1 ∧ Holds m' (C + 6) v ∧ TrieRep b base C m' F cnt ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt) m m' ∧
      Desc38 D 23 (trieVals38 b base C) m' ∧ c ≤ 2 * (348 * b + 81) := by
  refine MemSpec.mono (trieLookupOrInsertDyn38_spec desc fitD disjC disjT rep lay capOK capFit bw
    hk hpv k1 k2 k3 k4 pvCell) ?_
  rintro c m' ⟨cnt', h5, h6, hr, -, -, heq, hs, hkp, hd, hc⟩
  simp only [hF, Option.isSome_some, ↓reduceIte, Option.getD_some] at h5 h6 hr heq
  rw [← hF, Function.update_eq_self] at hr
  obtain rfl := heq trivial
  exact ⟨h5, h6, hr, hs, hkp, hd, hc⟩

public theorem trieLookupOrInsertDyn38_miss {b base C cnt cap pv D : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (hF : F k = none)
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 * cap ≤ D)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsertDyn38 D) m fun c m' ↦ ∃ cnt',
      Holds m' (C + 5) 0 ∧ Holds m' (C + 6) pv ∧
      TrieRep b base C m' (Function.update F k (some pv)) cnt' ∧
      cnt ≤ cnt' ∧ cnt' ≤ cnt + 4 * b ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧
      Desc38 D 23 (trieVals38 b base C) m' ∧ c ≤ 2 * (348 * b + 81) := by
  refine MemSpec.mono (trieLookupOrInsertDyn38_spec desc fitD disjC disjT rep lay capOK capFit bw
    hk hpv k1 k2 k3 k4 pvCell) ?_
  rintro c m' ⟨cnt', h5, h6, hr, hlo, hhi, -, hs, hkp, hd, hc⟩
  simp only [hF, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none] at h5 h6 hr
  exact ⟨cnt', h5, h6, hr, hlo, hhi, hs, hkp, hd, hc⟩

public theorem trieInitDyn38_spec {b base C D : ℕ} {m : Mem w}
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 ≤ D)
    (lay : C + 8 ≤ base) (fit : base + 4 < 2 ^ w) :
    MemSpec (trieInitDyn38 D) m fun c m' ↦ TrieRep b base C m' (fun _ ↦ none) 1 ∧
      Same 0 (C + 7) m m' ∧ Keeps (C + 8) base (base + 4) m m' ∧
      Desc38 D 23 (trieVals38 b base C) m' ∧ 15 ≤ c ∧ c ≤ 30 := by
  have hs := trieInit_spec (b := b) (m := erase38 D 23 m) lay fit
  rw [← specialize_trieInitT b] at hs
  refine MemSpec.mono (dynamic38_memSpec fitD (by rw [trieInitT_fieldBound]; omega) desc
    (MemSpec.mono hs fun c m₀ q ↦ ⟨q, by
      obtain ⟨-, hsame, hkeep, -⟩ := q
      exact (erase38_absent fitD m).of_same_keeps fitD hsame hkeep fun i hi ↦ by omega⟩)) ?_
  rintro c' m' ⟨c, m₀, ⟨hr, hsame, hkeep, rfl⟩, -, rfl, hc, hc'⟩
  exact ⟨hr.congr (overlay38_off _ _ (by omega) (by omega))
      (fun a h1 h2 ↦ overlay38_off _ _ (by omega) (by omega)),
    same_overlay38 desc hsame, keeps_overlay38 desc hkeep, overlay38_desc _ _ fitD, hc, by omega⟩

public theorem trieLookupOrInsertDyn38_realFree (D : ℕ) :
    (trieLookupOrInsertDyn38 D).RealFree = true := by
  rw [trieLookupOrInsertDyn38, dynamic38_realFree_eq D (trieVals38 0 0 0),
    specialize_trieLookupOrInsertT]
  exact trieLookupOrInsert_realFree 0 0 0

public theorem trieInitDyn38_realFree (D : ℕ) : (trieInitDyn38 D).RealFree = true := by
  rw [trieInitDyn38, dynamic38_realFree_eq D (trieVals38 0 0 0), specialize_trieInitT]
  exact trieInit_realFree 0 0

public theorem trieLookupOrInsertDyn38_safe {b base C cnt cap pv D : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (U : Catalogue w)
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 * cap ≤ D)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    SafeAtG U (trieLookupOrInsertDyn38 D) m :=
  SafeAtG.of_realFree_memSpec (trieLookupOrInsertDyn38_realFree D)
    (trieLookupOrInsertDyn38_spec desc fitD disjC disjT rep lay capOK capFit bw hk hpv k1 k2 k3 k4
      pvCell)

public theorem trieInitDyn38_safe {b base C D : ℕ} {m : Mem w} (U : Catalogue w)
    (desc : Desc38 D 23 (trieVals38 b base C) m) (fitD : D + 23 ≤ 2 ^ w)
    (disjC : D + 23 ≤ C ∨ C + 17 ≤ D) (disjT : D + 23 ≤ base ∨ base + 4 ≤ D)
    (lay : C + 8 ≤ base) (fit : base + 4 < 2 ^ w) : SafeAtG U (trieInitDyn38 D) m :=
  SafeAtG.of_realFree_memSpec (trieInitDyn38_realFree D)
    (trieInitDyn38_spec desc fitD disjC disjT lay fit)

end TrieDyn

@[expose] public def storeWords38 : ℕ → List ℕ → Stmt
  | _, [] => .prim (.wordConst 0 0)
  | a, v :: vs => .seq (storeConstCell v a) (storeWords38 (a + 1) vs)

section Demo
variable {w : ℕ}

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

public theorem storeWords38_spec (l : List ℕ) :
    ∀ (a : ℕ) (m : Mem w), a + l.length ≤ 2 ^ w → (∀ v ∈ l, v < 2 ^ w) →
      MemSpec (storeWords38 a l) m fun _ m' ↦ (∀ i (h : i < l.length), Holds m' (a + i) l[i]) ∧
        ∀ x, x < 2 ^ w → (x < a ∨ a + l.length ≤ x) →
          m' (BitVec.ofNat w x) = m (BitVec.ofNat w x) := by
  induction l with
  | nil =>
    intro a m _ _
    refine MemSpec.mono (Q₁ := fun _ m' ↦ m' = m) ?_ ?_
    · intro tape cursor σ hσ
      exact ⟨1, _, Exec.wordConst 0 (Nat.two_pow_pos w), by simp [hσ]⟩
    · rintro _ _ rfl
      exact ⟨fun i h ↦ absurd h (by simp), fun _ _ _ ↦ rfl⟩
  | cons v vs ih =>
    intro a m fit vfit
    simp only [List.length_cons] at fit
    refine MemSpec.bind (storeConstCell_spec (vfit v (by simp)) (by omega)) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine MemSpec.mono (ih (a + 1) _ (by omega) fun x hx ↦ vfit x (by simp [hx])) ?_
    rintro _ m' ⟨hh, hf⟩
    refine ⟨fun i hi ↦ ?_, fun x fx hx ↦ ?_⟩
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Holds, Nat.add_zero]
        rw [hf a (by omega) (by left; omega), cellUpdate_same]
      | succ i =>
        have := hh i (by simp at hi; omega)
        simp only [List.getElem_cons_succ]
        rw [show a + (i + 1) = a + 1 + i by omega]
        exact this
    · simp only [List.length_cons] at hx
      rw [hf x fx (by omega), cellUpdate_other _ _ fx (by omega) (by omega)]

@[expose] public def trieDescList38 (b base C : ℕ) : List ℕ := (List.range 23).map (trieVals38 b base C)

@[expose] public def trieDemoDyn38 (C hc : ℕ) (desc : List ℕ) (key : Key) : Stmt :=
  .seq (storeWords38 8 desc)
  (.seq (trieInitDyn38 8)
  (.seq (storeWords38 C [key.1, key.2.1, key.2.2.1, key.2.2.2, 0])
  (.seq (trieLookupOrInsertDyn38 8)
  (.seq (copyWordCell (C + 5) hc)
  (.seq (storeConstCell 7 (C + 4)) (trieLookupOrInsertDyn38 8))))))

public theorem trieDemoDyn38_spec {b base C hc cap : ℕ} {key : Key} (m : Mem w)
    (hC : 31 ≤ C) (hc1 : C + 17 ≤ hc) (hc2 : hc < base) (capOK : 1 + 8 * b ≤ cap)
    (capFit : base + 4 * cap < 2 ^ w) (bw : b ≤ w) (hk : InRange b key) (seven : 7 < 2 ^ w) :
    MemSpec (trieDemoDyn38 C hc (trieDescList38 b base C) key) m fun _ m' ↦
      Holds m' hc 0 ∧ Holds m' (C + 5) 1 ∧ Holds m' (C + 6) 0 ∧
        Desc38 8 23 (trieVals38 b base C) m' := by
  have bfit : b < 2 ^ w := lt_of_le_of_lt bw Nat.lt_two_pow_self
  have pw : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) bw
  obtain ⟨r1, r2, r3, r4⟩ := hk
  unfold trieDemoDyn38
  refine MemSpec.bind (storeWords38_spec _ 8 m (by simp [trieDescList38]; omega) fun v hv ↦ ?_) ?_
  · simp only [trieDescList38, List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [trieVals38]; omega
    | j + 6, _ => simp only [trieVals38]; omega
  rintro _ m0 ⟨hd0, -⟩
  have desc0 : Desc38 8 23 (trieVals38 b base C) m0 := fun i hi ↦ by
    have := hd0 i (by simp [trieDescList38]; omega)
    simpa [trieDescList38] using this
  refine MemSpec.bind (trieInitDyn38_spec (b := b) desc0 (by omega) (Or.inl (by omega))
    (Or.inl (by omega)) (by omega) (by omega)) ?_
  rintro _ m1 ⟨rep1, -, -, desc1, -, -⟩
  refine MemSpec.bind (storeWords38_spec _ C m1 (by simp; omega) fun v hv ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega) ?_
  rintro _ m2 ⟨hk2, fr2⟩
  simp only [List.length_cons, List.length_nil] at fr2
  have desc2 : Desc38 8 23 (trieVals38 b base C) m2 := fun i hi ↦
    (fr2 (8 + i) (by omega) (Or.inl (by omega))).trans (desc1 i hi)
  have rep2 := rep1.congr (fr2 (C + 7) (by omega) (Or.inr (by omega)))
    fun a h1 h2 ↦ fr2 a (by omega) (Or.inr (by omega))
  have e0 : Holds m2 C key.1 := by simpa using hk2 0 (by simp)
  have e1 : Holds m2 (C + 1) key.2.1 := by simpa using hk2 1 (by simp)
  have e2 : Holds m2 (C + 2) key.2.2.1 := by simpa using hk2 2 (by simp)
  have e3 : Holds m2 (C + 3) key.2.2.2 := by simpa using hk2 3 (by simp)
  have e4 : Holds m2 (C + 4) 0 := by simpa using hk2 4 (by simp)
  refine MemSpec.bind (trieLookupOrInsertDyn38_miss (cap := cap) (k := key) (pv := 0) rfl desc2
    (by omega) (Or.inl (by omega)) (Or.inl (by omega)) rep2 (by omega) (by omega) capFit bw
    ⟨r1, r2, r3, r4⟩ (by omega) e0 e1 e2 e3 e4) ?_
  rintro _ m3 ⟨cnt1, h5, h6, rep3, -, hhi, hs3, -, desc3, -⟩
  mstep copyWordCell_spec h5
  mstep storeConstCell_spec
  have k1 : Holds (cellUpdate (cellUpdate m3 hc (.word (BitVec.ofNat w 0))) (C + 4)
      (.word (BitVec.ofNat w 7))) C key.1 := by
    simp only [Holds]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      hs3 C (by omega) (by omega) (by omega)]; exact e0
  have k2 : Holds (cellUpdate (cellUpdate m3 hc (.word (BitVec.ofNat w 0))) (C + 4)
      (.word (BitVec.ofNat w 7))) (C + 1) key.2.1 := by
    simp only [Holds]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      hs3 (C + 1) (by omega) (by omega) (by omega)]; exact e1
  have k3 : Holds (cellUpdate (cellUpdate m3 hc (.word (BitVec.ofNat w 0))) (C + 4)
      (.word (BitVec.ofNat w 7))) (C + 2) key.2.2.1 := by
    simp only [Holds]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      hs3 (C + 2) (by omega) (by omega) (by omega)]; exact e2
  have k4 : Holds (cellUpdate (cellUpdate m3 hc (.word (BitVec.ofNat w 0))) (C + 4)
      (.word (BitVec.ofNat w 7))) (C + 3) key.2.2.2 := by
    simp only [Holds]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      hs3 (C + 3) (by omega) (by omega) (by omega)]; exact e3
  have desc5 : Desc38 8 23 (trieVals38 b base C) (cellUpdate (cellUpdate m3 hc
      (.word (BitVec.ofNat w 0))) (C + 4) (.word (BitVec.ofNat w 7))) := fun i hi ↦ by
    simp only [Holds]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact desc3 i hi
  refine MemSpec.mono (trieLookupOrInsertDyn38_hit (cap := cap) (k := key) (pv := 7) (v := 0)
    (Function.update_self _ _ _) desc5 (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    (rep3.congr (by simp (disch := omega) only [cellUpdate_other])
      fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other])
    (by omega) (by omega) capFit bw ⟨r1, r2, r3, r4⟩ (by omega) k1 k2 k3 k4 (by hread)) ?_
  rintro _ m' ⟨g5, g6, -, -, hk', d', -⟩
  exact ⟨(hk' hc (by omega) (by omega) (Or.inl hc2)).trans (by hread), g5, g6, d'⟩

@[expose] public def trieDemoA38 : Stmt := trieDemoDyn38 40 60 (trieDescList38 2 64 40) (1, 2, 3, 0)

@[expose] public def trieDemoB38 : Stmt :=
  trieDemoDyn38 100 120 (trieDescList38 3 160 100) (5, 0, 7, 1)

public theorem trieDemoA38_shape : trieDemoA38 =
    .seq (storeWords38 8 (trieDescList38 2 64 40))
    (.seq (trieInitDyn38 8)
    (.seq (storeWords38 40 [1, 2, 3, 0, 0])
    (.seq (trieLookupOrInsertDyn38 8)
    (.seq (copyWordCell 45 60)
    (.seq (storeConstCell 7 44) (trieLookupOrInsertDyn38 8)))))) := rfl

public theorem trieDemoB38_shape : trieDemoB38 =
    .seq (storeWords38 8 (trieDescList38 3 160 100))
    (.seq (trieInitDyn38 8)
    (.seq (storeWords38 100 [5, 0, 7, 1, 0])
    (.seq (trieLookupOrInsertDyn38 8)
    (.seq (copyWordCell 105 120)
    (.seq (storeConstCell 7 104) (trieLookupOrInsertDyn38 8)))))) := rfl

public theorem trieDemoA38_spec (hw : 9 ≤ w) (m : Mem w) :
    MemSpec trieDemoA38 m fun _ m' ↦ Holds m' 60 0 ∧ Holds m' 45 1 ∧ Holds m' 46 0 ∧
      Desc38 8 23 (trieVals38 2 64 40) m' := by
  have big : 512 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 9 ≤ 2 ^ w)
  exact trieDemoDyn38_spec (cap := 20) m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by simp [InRange]) (by omega)

public theorem trieDemoB38_spec (hw : 9 ≤ w) (m : Mem w) :
    MemSpec trieDemoB38 m fun _ m' ↦ Holds m' 120 0 ∧ Holds m' 105 1 ∧ Holds m' 106 0 ∧
      Desc38 8 23 (trieVals38 3 160 100) m' := by
  have big : 512 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 9 ≤ 2 ^ w)
  exact trieDemoDyn38_spec (cap := 30) m (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by simp [InRange]) (by omega)

end Demo

#print axioms step_lift
#print axioms step_absent_back
#print axioms step_read_lift
#print axioms exec_absent_back
#print axioms exec_sim
#print axioms dynamic38_memSpec
#print axioms dynamic38_realFree_eq
#print axioms dynamic38_safe
#print axioms Absent38.of_only
#print axioms Absent38.of_frameOn
#print axioms Absent38.of_same_keeps
#print axioms same_overlay38
#print axioms keeps_overlay38
#print axioms only_overlay38
#print axioms specialize_trieLookupOrInsertT
#print axioms specialize_trieInitT
#print axioms trieLookupOrInsertDyn38_spec
#print axioms trieLookupOrInsertDyn38_hit
#print axioms trieLookupOrInsertDyn38_miss
#print axioms trieInitDyn38_spec
#print axioms trieLookupOrInsertDyn38_realFree
#print axioms trieInitDyn38_realFree
#print axioms trieLookupOrInsertDyn38_safe
#print axioms trieInitDyn38_safe
#print axioms storeWords38_spec
#print axioms trieDemoDyn38_spec
#print axioms trieDemoA38_shape
#print axioms trieDemoB38_shape
#print axioms trieDemoA38_spec
#print axioms trieDemoB38_spec

end BeyondImp038Dyn
