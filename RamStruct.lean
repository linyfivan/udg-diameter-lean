module

public import RamExec
import all RealRam

namespace UDG.Ram

public structure Store (w : ℕ) where
  reg : Register → Option (Value w)
  memory : BitVec w → Option (Value w)

@[expose] public def Store.at {w : ℕ} (σ : Store w) (pc : ℕ) : MachineState w :=
  ⟨pc, σ.reg, σ.memory⟩

@[expose] public def MachineState.store {w : ℕ} (s : MachineState w) : Store w :=
  ⟨s.reg, s.memory⟩

@[expose] public def Instruction.IsStraight : Instruction → Prop
  | .jump _ | .branch .. | .returnFinite _ | .returnInfinity => False
  | _ => True

@[expose] public def Action.shiftPc {w : ℕ} (b : ℕ) :
    Action (MachineState w) ℕ∞ → Action (MachineState w) ℕ∞
  | .next s => .next { s with pc := s.pc + b }
  | .readBit resume => .readBit fun x ↦ { resume x with pc := (resume x).pc + b }
  | .ret r => .ret r
  | .fault => .fault

public theorem machineStep_straight {w : ℕ} {code : Program} {b : ℕ} {i : Instruction}
    (straight : i.IsStraight) (fetch : code[b]? = some i) (σ : Store w) :
    machineStep code (σ.at b) = Action.shiftPc b (machineStep #[i] (σ.at 0)) := by
  have single : (#[i] : Program)[(σ.at 0).pc]? = some i := rfl
  have fetchAt : code[(σ.at b).pc]? = some i := fetch
  unfold machineStep
  rw [fetchAt, single]
  cases i with
  | jump | branch | returnFinite | returnInfinity => exact absurd straight id
  | wordConst dst c =>
    by_cases hc : c < 2 ^ w <;> simp [hc, Action.shiftPc, setReg, Store.at, Nat.add_comm]
  | realConst => simp [Action.shiftPc, setReg, Store.at, Nat.add_comm]
  | wordBinary op dst x y =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | wordNot dst src =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | realBinary op dst x y =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | realUnary op dst src =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | wordToReal dst src =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | realToWord dst src =>
    simp only [registerResult, Store.at]
    split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
  | load tag dst address =>
    simp only [Store.at]
    split
    · simp only [registerResult]
      split <;> simp_all [Action.shiftPc, setReg, Nat.add_comm]
    · simp [Action.shiftPc]
  | store address src =>
    simp only [Store.at]
    split <;> simp [Action.shiftPc, Nat.add_comm]
  | readBit dst => simp [Action.shiftPc, setReg, Store.at, Nat.add_comm]

public theorem machineStep_branch {w : ℕ} {code : Program} {b : ℕ} {t : Register} {z nz : ℕ}
    {v : BitVec w} (σ : Store w) (fetch : code[b]? = some (.branch t z nz))
    (test : σ.reg t = some (.word v)) :
    machineStep code (σ.at b) = .next (σ.at (if v = 0 then z else nz)) := by
  have fetchAt : code[(σ.at b).pc]? = some (.branch t z nz) := fetch
  unfold machineStep
  rw [fetchAt]
  simp [Store.at, test]

public theorem machineStep_jump {w : ℕ} {code : Program} {b target : ℕ} (σ : Store w)
    (fetch : code[b]? = some (.jump target)) :
    machineStep code (σ.at b) = .next (σ.at target) := by
  have fetchAt : code[(σ.at b).pc]? = some (.jump target) := fetch
  unfold machineStep
  rw [fetchAt]
  rfl

public theorem machineStep_returnFinite {w : ℕ} {code : Program} {b : ℕ} {src : Register}
    (σ : Store w) (fetch : code[b]? = some (.returnFinite src)) :
    machineStep code (σ.at b) = machineStep #[.returnFinite src] (σ.at 0) := by
  have fetchAt : code[(σ.at b).pc]? = some (.returnFinite src) := fetch
  have single : (#[.returnFinite src] : Program)[(σ.at 0).pc]? = some (.returnFinite src) := rfl
  unfold machineStep
  rw [fetchAt, single]
  rfl

public theorem machineStep_returnInfinity {w : ℕ} {code : Program} {b : ℕ}
    (σ : Store w) (fetch : code[b]? = some .returnInfinity) :
    machineStep code (σ.at b) = machineStep #[.returnInfinity] (σ.at 0) := by
  have fetchAt : code[(σ.at b).pc]? = some .returnInfinity := fetch
  have single : (#[.returnInfinity] : Program)[(σ.at 0).pc]? = some .returnInfinity := rfl
  unfold machineStep
  rw [fetchAt, single]

public inductive Stmt
  | prim (i : Instruction)
  | ret (src : Register)
  | retInf
  | seq (first second : Stmt)
  | ite (test : Register) (ifZero ifNonzero : Stmt)
  | loop (test : Register) (body : Stmt)

@[expose] public def Stmt.size : Stmt → ℕ
  | .prim _ | .ret _ | .retInf => 1
  | .seq a d => a.size + d.size
  | .ite _ x y => x.size + y.size + 2
  | .loop _ body => body.size + 2

@[expose] public def Stmt.compile : Stmt → ℕ → List Instruction
  | .prim i, _ => [i]
  | .ret src, _ => [.returnFinite src]
  | .retInf, _ => [.returnInfinity]
  | .seq a d, b => a.compile b ++ d.compile (b + a.size)
  | .ite t x y, b =>
    [.branch t (b + 1) (b + 2 + x.size)] ++ x.compile (b + 1) ++
      [.jump (b + 2 + x.size + y.size)] ++ y.compile (b + 2 + x.size)
  | .loop t body, b => [.branch t (b + 2 + body.size) (b + 1)] ++ body.compile (b + 1) ++ [.jump b]

public theorem Stmt.length_compile (st : Stmt) (b : ℕ) : (st.compile b).length = st.size := by
  induction st generalizing b with
  | prim | ret | retInf => rfl
  | seq a d iha ihd => simp [compile, size, iha, ihd]
  | ite t x y ihx ihy => simp [compile, size, ihx, ihy]; omega
  | loop t body ih => simp [compile, size, ih]

public inductive Outcome (w : ℕ)
  | normal (σ : Store w) (cursor : ℕ)
  | returned (result : ℕ∞)

public inductive Exec {w : ℕ} (tape : BitTape) : Stmt → Store w → ℕ → ℕ → Outcome w → Prop
  | prim {i σ σ' c} : i.IsStraight → machineStep #[i] (σ.at 0) = .next (σ'.at 1) →
      Exec tape (.prim i) σ c 1 (.normal σ' c)
  | primRead {i σ σ' c resume} : i.IsStraight → machineStep #[i] (σ.at 0) = .readBit resume →
      resume (tape c) = σ'.at 1 → Exec tape (.prim i) σ c 1 (.normal σ' (c + 1))
  | ret {src σ c r} : machineStep #[.returnFinite src] (σ.at 0) = .ret r →
      Exec tape (.ret src) σ c 1 (.returned r)
  | retInf {σ c} : Exec tape .retInf σ c 1 (.returned ⊤)
  | seqNormal {a d σ σ₁ c c₁ k₁ k₂ out} : Exec tape a σ c k₁ (.normal σ₁ c₁) →
      Exec tape d σ₁ c₁ k₂ out → Exec tape (.seq a d) σ c (k₁ + k₂) out
  | seqReturned {a d σ c k r} : Exec tape a σ c k (.returned r) →
      Exec tape (.seq a d) σ c k (.returned r)
  | iteZeroNormal {t x y σ σ' c c' k} : σ.reg t = some (.word 0) →
      Exec tape x σ c k (.normal σ' c') → Exec tape (.ite t x y) σ c (k + 2) (.normal σ' c')
  | iteZeroReturned {t x y σ c k r} : σ.reg t = some (.word 0) →
      Exec tape x σ c k (.returned r) → Exec tape (.ite t x y) σ c (k + 1) (.returned r)
  | iteNonzero {t x y σ c k out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      Exec tape y σ c k out → Exec tape (.ite t x y) σ c (k + 1) out
  | loopExit {t body σ c} : σ.reg t = some (.word 0) →
      Exec tape (.loop t body) σ c 1 (.normal σ c)
  | loopNormal {t body σ σ₁ c c₁ k₁ k₂ out} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      Exec tape body σ c k₁ (.normal σ₁ c₁) → Exec tape (.loop t body) σ₁ c₁ k₂ out →
      Exec tape (.loop t body) σ c (k₁ + 2 + k₂) out
  | loopReturned {t body σ c k r} {v : BitVec w} : σ.reg t = some (.word v) → v ≠ 0 →
      Exec tape body σ c k (.returned r) → Exec tape (.loop t body) σ c (k + 1) (.returned r)

@[expose] public def Contains (code : Program) (b : ℕ) (l : List Instruction) : Prop :=
  ∀ i (h : i < l.length), code[b + i]? = some l[i]

namespace Contains

variable {code : Program} {b : ℕ}

public theorem left {l₁ l₂ : List Instruction} (h : Contains code b (l₁ ++ l₂)) :
    Contains code b l₁ := by
  intro i hi
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

public theorem right {l₁ l₂ : List Instruction} (h : Contains code b (l₁ ++ l₂)) :
    Contains code (b + l₁.length) l₂ := by
  intro i hi
  have := h (l₁.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

public theorem head {x : Instruction} {l : List Instruction} (h : Contains code b (x :: l)) :
    code[b]? = some x :=
  h 0 (by simp)

public theorem congr {l : List Instruction} {b' : ℕ} (h : Contains code b l) (e : b = b') :
    Contains code b' l := e ▸ h

end Contains

public theorem Steps.at_eq {w : ℕ} {code : Program} {tape : BitTape} {σ σ' : Store w}
    {p p' q q' c k c' : ℕ} (h : Steps (machineStep code) tape (σ.at p) c k (σ'.at q) c')
    (hp : p = p') (hq : q = q') : Steps (machineStep code) tape (σ.at p') c k (σ'.at q') c' := by
  subst hp hq; exact h

@[expose] public def Reaches {w : ℕ} (code : Program) (tape : BitTape) (σ : Store w)
    (b c k finish : ℕ) : Outcome w → Prop
  | .normal σ' c' => Steps (machineStep code) tape (σ.at b) c k (σ'.at finish) c'
  | .returned r => ∃ (s : MachineState w) (c' k' : ℕ),
      Steps (machineStep code) tape (σ.at b) c k' s c' ∧ machineStep code s = .ret r ∧ k = k' + 1

public theorem Reaches.prepend {w : ℕ} {code : Program} {tape : BitTape} {σ₀ σ : Store w}
    {b₀ c₀ j b c k finish : ℕ} {out : Outcome w}
    (pre : Steps (machineStep code) tape (σ₀.at b₀) c₀ j (σ.at b) c)
    (h : Reaches code tape σ b c k finish out) : Reaches code tape σ₀ b₀ c₀ (j + k) finish out := by
  cases out with
  | normal σ' c' => exact pre.trans h
  | returned r =>
    obtain ⟨s, c', k', seg, ret, rfl⟩ := h
    exact ⟨s, c', j + k', pre.trans seg, ret, by omega⟩

public theorem Reaches.returned_finish {w : ℕ} {code : Program} {tape : BitTape} {σ : Store w}
    {b c k f k' : ℕ} {r : ℕ∞} (h : Reaches code tape σ b c k f (.returned r)) (f' : ℕ)
    (hk : k = k') : Reaches code tape σ b c k' f' (.returned r) := by
  subst hk; exact h

public theorem Steps.len_eq {S O : Type} {step : S → Action S O} {tape : BitTape} {s s' : S}
    {c k k' c' : ℕ} (h : Steps step tape s c k s' c') (hk : k = k') : Steps step tape s c k' s' c' := by
  subst hk; exact h

public theorem Reaches.finish_eq {w : ℕ} {code : Program} {tape : BitTape} {σ : Store w}
    {b c k f f' k' : ℕ} {out : Outcome w} (h : Reaches code tape σ b c k f out) (hf : f = f')
    (hk : k = k') : Reaches code tape σ b c k' f' out := by
  subst hf hk; exact h

public theorem Exec.compile_correct {w : ℕ} {tape : BitTape} {st : Stmt} {σ : Store w}
    {c k : ℕ} {out : Outcome w} (run : Exec tape st σ c k out) :
    ∀ (code : Program) (b : ℕ), Contains code b (st.compile b) →
      Reaches code tape σ b c k (b + st.size) out := by
  induction run with
  | @prim i σ σ' c straight step =>
    intro code b h
    have e := machineStep_straight straight (h.head) σ
    rw [step] at e
    show Steps _ _ _ _ _ _ _
    have : σ'.at (b + 1) = { σ'.at 1 with pc := (σ'.at 1).pc + b } := by
      simp [Store.at, Nat.add_comm]
    rw [show b + Stmt.size (.prim i) = b + 1 from rfl, this]
    exact Steps.single e
  | @primRead i σ σ' c resume straight step resumed =>
    intro code b h
    have e := machineStep_straight straight (h.head) σ
    rw [step] at e
    show Steps _ _ _ _ _ _ _
    have : σ'.at (b + 1) =
        (fun x ↦ { resume x with pc := (resume x).pc + b }) (tape c) := by
      simp [resumed, Store.at, Nat.add_comm]
    rw [show b + Stmt.size (.prim i) = b + 1 from rfl, this]
    exact Steps.singleRead e
  | @ret src σ c r step =>
    intro code b h
    exact ⟨σ.at b, c, 0, .refl _ _, (machineStep_returnFinite σ h.head).trans step, rfl⟩
  | @retInf σ c =>
    intro code b h
    refine ⟨σ.at b, c, 0, .refl _ _, ?_, rfl⟩
    rw [machineStep_returnInfinity σ h.head]
    rfl
  | @seqNormal a d σ σ₁ c c₁ k₁ k₂ out _ _ iha ihd =>
    intro code b h
    have ha := iha code b h.left
    have hd := ihd code (b + a.size) (h.right.congr (by rw [Stmt.length_compile]))
    exact (Reaches.prepend ha hd).finish_eq (by simp [Stmt.size]; omega) rfl
  | @seqReturned a d σ c k r _ iha =>
    intro code b h
    exact iha code b h.left
  | @iteZeroNormal t x y σ σ' c c' k test _ ihx =>
    intro code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [ite_true] at br
    have hx := ihx code (b + 1) (h.right.left.congr (by simp))
    have jfetch : code[b + 1 + x.size]? = some (.jump (b + 2 + x.size + y.size)) := by
      refine Eq.trans ?_ h.right.right.left.head
      congr 1
      simp [Stmt.length_compile]
    have jmp := machineStep_jump σ' jfetch
    have hx' : Steps (machineStep code) tape (σ.at (b + 1)) c k (σ'.at (b + 1 + x.size)) c' := hx
    have all := (Steps.single (tape := tape) (c := c) br).trans (hx'.trans (Steps.single (c := c') jmp))
    exact (all.at_eq rfl (by simp [Stmt.size]; omega)).len_eq (by omega)
  | @iteZeroReturned t x y σ c k r test _ ihx =>
    intro code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [ite_true] at br
    have hx := ihx code (b + 1) (h.right.left.congr (by simp))
    exact (Reaches.prepend (Steps.single (tape := tape) (c := c) br) hx).returned_finish _
      (Nat.add_comm _ _)
  | @iteNonzero t x y σ c k out v test nz _ ihy =>
    intro code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [nz, ite_false] at br
    have hy := ihy code (b + 2 + x.size)
      (h.right.right.right.congr (by simp [Stmt.length_compile]; omega))
    exact (Reaches.prepend (Steps.single (tape := tape) (c := c) br) hy).finish_eq
      (by simp [Stmt.size]; omega) (Nat.add_comm _ _)
  | @loopExit t body σ c test =>
    intro code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [ite_true] at br
    exact (Steps.single (tape := tape) (c := c) br).at_eq rfl (by simp [Stmt.size]; omega)
  | @loopNormal t body σ σ₁ c c₁ k₁ k₂ out v test nz _ _ ihbody ihloop =>
    intro code b h
    have hloop := ihloop code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [nz, ite_false] at br
    have hb := ihbody code (b + 1) (h.right.left.congr (by simp))
    have jfetch : code[b + 1 + body.size]? = some (.jump b) := by
      refine Eq.trans ?_ h.right.right.head
      congr 1
      simp [Stmt.length_compile]
    have jmp := machineStep_jump σ₁ jfetch
    have hb' : Steps (machineStep code) tape (σ.at (b + 1)) c k₁ (σ₁.at (b + 1 + body.size)) c₁ := hb
    have pre := (Steps.single (tape := tape) (c := c) br).trans (hb'.trans (Steps.single (c := c₁) jmp))
    exact (Reaches.prepend pre hloop).finish_eq rfl (by omega)
  | @loopReturned t body σ c k r v test nz _ ihbody =>
    intro code b h
    simp only [Stmt.compile, List.append_assoc] at h
    have br := machineStep_branch σ h.head test
    simp only [nz, ite_false] at br
    have hb := ihbody code (b + 1) (h.right.left.congr (by simp))
    exact (Reaches.prepend (Steps.single (tape := tape) (c := c) br) hb).returned_finish _
      (Nat.add_comm _ _)

@[expose] public def Stmt.toProgram (st : Stmt) : Program := (st.compile 0).toArray

public theorem Stmt.contains_toProgram (st : Stmt) : Contains st.toProgram 0 (st.compile 0) := by
  intro i h
  simp [Stmt.toProgram, h]

end UDG.Ram

namespace UDG.Spec

open UDG.Ram

public theorem returns_of_exec {st : Stmt} {K n : ℕ} {point : Input n} {tape : BitTape}
    {initial : MachineState (wordWidth K n)} {k : ℕ} {result : ℕ∞}
    (init : initialState (wordWidth K n) point = some initial)
    (run : Exec tape st initial.store 0 k (.returned result)) :
    observe st.toProgram K point tape k = .returned result k ∧
      (∀ m, observe st.toProgram K point tape m ≠ .faulted) ∧
      Returns st.toProgram K point tape ∧
      machineRuntime st.toProgram K point tape = (k : ENNReal) := by
  have pc0 : initial.pc = 0 := by
    unfold initialState at init
    split_ifs at init
    cases init
    rfl
  have atZero : initial.store.at 0 = initial := by
    cases initial; simp_all [MachineState.store, Store.at]
  obtain ⟨s, c', k', seg, ret, rfl⟩ :=
    run.compile_correct st.toProgram 0 st.contains_toProgram
  rw [atZero] at seg
  exact returns_of_steps init seg ret

#print axioms UDG.Ram.machineStep_straight
#print axioms UDG.Ram.Exec.compile_correct
#print axioms returns_of_exec

end UDG.Spec
