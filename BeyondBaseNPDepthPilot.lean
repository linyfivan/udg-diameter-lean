module

public import BeyondImp037NPCatalogueAudit
import all RealRam

set_option autoImplicit false

namespace UDG.Ram.BaseNPDepth

open UDG.Ram

public abbrev Abs := List (Option ℕ)

public def Abs.get (A : Abs) (r : Register) : Option ℕ := A.getD r.val none

public def Abs.dep (A : Abs) (r : Register) : ℕ := (A.get r).getD 0

public def Abs.put (A : Abs) (r : Register) (v : Option ℕ) : Abs :=
  (List.finRange 8).map fun i ↦ if i = r then v else A.get i

public def leO : Option ℕ → Option ℕ → Bool
  | none, _ => true
  | some _, none => false
  | some d, some e => decide (d ≤ e)

public def Abs.le (A B : Abs) : Bool := (List.finRange 8).all fun r ↦ leO (A.get r) (B.get r)

public def xfer (M : ℕ) (A : Abs) : Instruction → Abs
  | .wordConst d _ => A.put d none
  | .realConst d _ => A.put d (some 0)
  | .wordBinary _ d _ _ => A.put d none
  | .wordNot d _ => A.put d none
  | .realBinary op d x y =>
      match op with
      | .eq | .lt | .le => A.put d none
      | _ => A.put d (some (max (A.dep x) (A.dep y) + 1))
  | .realUnary _ d x => A.put d (some (A.dep x + 1))
  | .wordToReal d _ => A.put d (some 0)
  | .realToWord d _ => A.put d none
  | .load .word d _ => A.put d none
  | .load .real d _ => A.put d (some M)
  | .readBit d => A.put d none
  | _ => A

public def certAt (cert : Array Abs) (dflt : Abs) (pc : ℕ) : Abs := cert.getD pc dflt

public def okAt (code : Program) (cert : Array Abs) (dflt : Abs) (M : ℕ) (C : List ℚ)
    (pc : ℕ) : Bool :=
  let A := certAt cert dflt pc
  match code[pc]? with
  | none => true
  | some i =>
    match i with
    | .jump t => A.le (certAt cert dflt t)
    | .branch _ z nz => A.le (certAt cert dflt z) && A.le (certAt cert dflt nz)
    | .returnFinite _ => true
    | .returnInfinity => true
    | .store _ src => leO (A.get src) (some M) && A.le (certAt cert dflt (pc + 1))
    | .realConst _ q => decide (q ∈ C) && (xfer M A i).le (certAt cert dflt (pc + 1))
    | _ => (xfer M A i).le (certAt cert dflt (pc + 1))

public def chk (code : Program) (cert : Array Abs) (dflt : Abs) (M : ℕ) (C : List ℚ) : Bool :=
  (List.range code.size).all (okAt code cert dflt M C)

public def bounded (cert : Array Abs) (dflt : Abs) (M D : ℕ) : Bool :=
  decide (M ≤ D) && (dflt :: cert.toList).all fun A ↦ (List.finRange 8).all fun r ↦ leO (A.get r) (some D)

public def RegOK {w : ℕ} (L : Set ℝ) (a : Option ℕ) (v : Option (Value w)) : Prop :=
  ∀ x, v = some (.real x) → ∃ d, a = some d ∧ x ∈ Adm L d

public def MemOK {w : ℕ} (L : Set ℝ) (M : ℕ) (m : BitVec w → Option (Value w)) : Prop :=
  ∀ a x, m a = some (.real x) → x ∈ Adm L M

public def Inv {w : ℕ} (L : Set ℝ) (cert : Array Abs) (dflt : Abs) (M : ℕ)
    (s : MachineState w) : Prop :=
  (∀ r, RegOK L ((certAt cert dflt s.pc).get r) (s.reg r)) ∧ MemOK L M s.memory

public theorem leO_regOK {w : ℕ} {L : Set ℝ} {a b : Option ℕ} {v : Option (Value w)}
    (h : leO a b = true) (ok : RegOK L a v) : RegOK L b v := by
  intro x hx
  obtain ⟨d, rfl, hd⟩ := ok x hx
  cases b with
  | none => simp [leO] at h
  | some e =>
    simp only [leO, decide_eq_true_eq] at h
    exact ⟨e, rfl, Adm.mono L h hd⟩

public theorem le_get {A B : Abs} (h : A.le B = true) (r : Register) : leO (A.get r) (B.get r) = true := by
  simp only [Abs.le, List.all_eq_true] at h
  exact h r (List.mem_finRange r)

public theorem regs_mono {w : ℕ} {L : Set ℝ} {A B : Abs} {reg : Register → Option (Value w)}
    (h : A.le B = true) (ok : ∀ r, RegOK L (A.get r) (reg r)) : ∀ r, RegOK L (B.get r) (reg r) :=
  fun r ↦ leO_regOK (le_get h r) (ok r)

public theorem put_get (A : Abs) (d r : Register) (v : Option ℕ) :
    (A.put d v).get r = if r = d then v else A.get r := by
  simp only [Abs.put, Abs.get]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  simp

public theorem regOK_none_word {w : ℕ} {L : Set ℝ} (u : BitVec w) :
    RegOK L none (some (Value.word u)) := by
  intro x hx; cases hx

public theorem regOK_real {w : ℕ} {L : Set ℝ} {d : ℕ} {x : ℝ} (hx : x ∈ Adm L d) :
    RegOK (w := w) L (some d) (some (.real x)) := by
  intro y hy
  simp only [Option.some.injEq, Value.real.injEq] at hy
  exact ⟨d, rfl, hy ▸ hx⟩

private theorem regs_setReg {w : ℕ} {L : Set ℝ} {A : Abs} {s : MachineState w} {d : Register}
    {a : Option ℕ} {v : Value w} (ok : ∀ r, RegOK L (A.get r) (s.reg r))
    (hv : RegOK L a (some v)) :
    ∀ r, RegOK L ((A.put d a).get r) ((setReg s d v).reg r) := by
  intro r
  rw [put_get]
  simp only [setReg]
  split
  · exact hv
  · exact ok r

public theorem dep_adm {w : ℕ} {L : Set ℝ} {A : Abs} {reg : Register → Option (Value w)}
    (ok : ∀ r, RegOK L (A.get r) (reg r)) (r : Register) {x : ℝ}
    (hx : reg r = some (.real x)) : x ∈ Adm L (A.dep r) := by
  obtain ⟨d, hd, hxd⟩ := ok r x hx
  simp only [Abs.dep, hd, Option.getD_some]
  exact hxd

section Sound

variable {w : ℕ} {L : Set ℝ} {code : Program} {cert : Array Abs} {dflt : Abs} {M : ℕ}
  {C : List ℚ}

private theorem okAt_of_chk (h : chk code cert dflt M C = true) {pc : ℕ} (hpc : pc < code.size) :
    okAt code cert dflt M C pc = true := by
  simp only [chk, List.all_eq_true, List.mem_range] at h
  exact h pc hpc

private theorem wordBinary_word {op : WordBinaryOp} {a b v : Value w}
    (h : evalWordBinary op a b = some v) : ∃ u, v = .word u := by
  cases a <;> cases b <;> cases op <;>
    simp only [evalWordBinary, comparisonWord, Option.some.injEq, reduceCtorEq] at h <;>
    (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    first | exact ⟨_, h.symm⟩ | cases h

private theorem bin_adm {op : RealBinaryOp} {a b v : Value w} {d : ℕ}
    (h : evalRealBinary op a b = some v)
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

private theorem un_adm {op : RealUnaryOp} {a v : Value w} {d : ℕ}
    (h : evalRealUnary op a = some v) (ha : ∀ x, a = .real x → x ∈ Adm L d) :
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

private theorem regOK_of_adm {a : Option ℕ} {v : Value w} {d : ℕ} (ha : a = some d)
    (hv : ∀ x, v = .real x → x ∈ Adm L d) : RegOK L a (some v) := by
  intro x hx
  simp only [Option.some.injEq] at hx
  exact ⟨d, ha, hv x hx⟩

public theorem inv_next (hchk : chk code cert dflt M C = true)
    (consts : ∀ q ∈ C, ((q : ℚ) : ℝ) ∈ L) (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ L)
    {s t : MachineState w} (hinv : Inv L cert dflt M s) (step : machineStep code s = .next t) :
    Inv L cert dflt M t := by
  obtain ⟨hreg, hmem⟩ := hinv
  unfold machineStep at step
  cases hcode : code[s.pc]? with
  | none => rw [hcode] at step; cases step
  | some i =>
    rw [hcode] at step
    have hpc : s.pc < code.size := by
      rcases Array.getElem?_eq_some_iff.mp hcode with ⟨h, _⟩; exact h
    have ok := okAt_of_chk hchk hpc
    simp only [okAt, hcode] at ok
    set A := certAt cert dflt s.pc with hA

    have fin : ∀ (a : Option ℕ) (d : Register) (v : Value w),
        (A.put d a).le (certAt cert dflt (s.pc + 1)) = true → RegOK L a (some v) →
        Inv L cert dflt M (setReg s d v) := by
      intro a d v hle hv
      refine ⟨?_, ?_⟩
      · have := regs_setReg (d := d) (a := a) (v := v) hreg hv
        simpa [setReg] using regs_mono hle this
      · simpa [setReg] using hmem
    cases i with
    | wordConst d c =>
      dsimp only at step
      split at step
      · cases step; exact fin none d _ ok (regOK_none_word _)
      · cases step
    | realConst d q =>
      dsimp only at step
      cases step
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      refine fin (some 0) d _ ok.2 (regOK_real ?_)
      exact Adm.mono L (Nat.zero_le 0) (consts q ok.1)
    | wordBinary op d x y =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        obtain ⟨u, rfl⟩ : ∃ u, v = .word u := by
          revert hv
          cases s.reg x <;> cases s.reg y <;> simp only [Option.bind_eq_bind, Option.bind_none,
            Option.bind_some, reduceCtorEq, imp_false, not_false_eq_true, false_implies]
          intro h; exact wordBinary_word h
        exact fin none d _ ok (regOK_none_word _)
    | wordNot d x =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        obtain ⟨u, rfl⟩ : ∃ u, v = .word u := by
          revert hv
          cases s.reg x with
          | none => simp
          | some a =>
            cases a with
            | real _ => simp [evalWordNot]
            | word u => simp only [Option.bind_some, evalWordNot, Option.some.injEq]; exact fun h ↦ ⟨_, h.symm⟩
        exact fin none d _ ok (regOK_none_word _)
    | realBinary op d x y =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        cases hx : s.reg x with
        | none => simp [hx] at hv
        | some a =>
          cases hy : s.reg y with
          | none => simp [hx, hy] at hv
          | some b =>
            simp only [hx, hy, Option.bind_eq_bind, Option.bind_some] at hv
            have ha : ∀ z, a = .real z → z ∈ Adm L (max (A.dep x) (A.dep y)) := by
              rintro z rfl
              exact Adm.mono L (le_max_left _ _) (dep_adm hreg x hx)
            have hb : ∀ z, b = .real z → z ∈ Adm L (max (A.dep x) (A.dep y)) := by
              rintro z rfl
              exact Adm.mono L (le_max_right _ _) (dep_adm hreg y hy)
            cases op
            case add | sub | mul | div =>
              exact fin _ d v ok (regOK_of_adm rfl (bin_adm hv ha hb))
            all_goals
              cases a <;> cases b <;> simp only [evalRealBinary, reduceCtorEq] at hv
              simp only [Option.some.injEq] at hv
              subst hv
              exact fin none d _ ok (by simp only [comparisonWord]; exact regOK_none_word _)
    | realUnary op d x =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        cases hx : s.reg x with
        | none => simp [hx] at hv
        | some a =>
          simp only [hx, Option.bind_some] at hv
          have ha : ∀ z, a = .real z → z ∈ Adm L (A.dep x) := by
            rintro z rfl; exact dep_adm hreg x hx
          exact fin _ d v ok (regOK_of_adm rfl (un_adm hv ha))
    | wordToReal d x =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        cases hx : s.reg x with
        | none => simp [hx] at hv
        | some a =>
          simp only [hx, Option.bind_some] at hv
          cases a with
          | real _ => simp [evalWordToReal] at hv
          | word u =>
            simp only [evalWordToReal, Option.some.injEq] at hv
            subst hv
            exact fin _ d _ ok (regOK_real (Adm.mono L (Nat.zero_le 0)
              (words _ u.isLt)))
    | realToWord d x =>
      dsimp only at step
      simp only [registerResult] at step
      split at step
      · cases step
      · rename_i v hv
        cases step
        obtain ⟨u, rfl⟩ : ∃ u, v = .word u := by
          cases hx : s.reg x with
          | none => simp [hx] at hv
          | some a =>
            simp only [hx, Option.bind_some] at hv
            cases a with
            | word _ => simp [evalRealToWord] at hv
            | real r =>
              simp only [evalRealToWord] at hv
              split at hv
              · exact ⟨_, (Option.some.inj hv).symm⟩
              · cases hv
        exact fin none d _ ok (regOK_none_word _)
    | load tag d ad =>
      dsimp only at step
      split at step
      · rename_i a _
        simp only [registerResult] at step
        split at step
        · cases step
        · rename_i v hv
          cases step
          have hm : s.memory a = some v ∧ matchesTag tag v = true := by
            simpa [Option.filter_eq_some_iff] using hv
          cases tag with
          | word =>
            cases v with
            | real _ => simp [matchesTag] at hm
            | word u => exact fin none d _ ok (regOK_none_word _)
          | real =>
            cases v with
            | word _ => simp [matchesTag] at hm
            | real z => exact fin _ d _ ok (regOK_real (hmem a z hm.1))
      · cases step
    | store ad src =>
      dsimp only at step
      split at step
      · rename_i a v _ hv
        cases step
        simp only [Bool.and_eq_true] at ok
        refine ⟨?_, ?_⟩
        · exact regs_mono ok.2 hreg
        · intro b z hz
          dsimp only at hz
          split at hz
          · simp only [Option.some.injEq] at hz
            subst hz
            obtain ⟨e, he, hze⟩ := hreg src z hv
            have hle := ok.1
            rw [he] at hle
            simp only [leO, decide_eq_true_eq] at hle
            exact Adm.mono L hle hze
          · exact hmem b z hz
      · cases step
    | jump tg =>
      dsimp only at step
      cases step
      exact ⟨regs_mono ok hreg, hmem⟩
    | branch tst z nz =>
      dsimp only at step
      split at step
      · cases step
        simp only [Bool.and_eq_true] at ok
        refine ⟨?_, hmem⟩
        dsimp only
        split
        · exact regs_mono ok.1 hreg
        · exact regs_mono ok.2 hreg
      · cases step
    | readBit d => dsimp only at step; cases step
    | returnFinite r => dsimp only at step; split at step <;> cases step
    | returnInfinity => dsimp only at step; cases step

public theorem inv_read (hchk : chk code cert dflt M C = true)
    {s : MachineState w} {resume : Bool → MachineState w} (hinv : Inv L cert dflt M s)
    (step : machineStep code s = .readBit resume) (b : Bool) : Inv L cert dflt M (resume b) := by
  obtain ⟨hreg, hmem⟩ := hinv
  unfold machineStep at step
  cases hcode : code[s.pc]? with
  | none => rw [hcode] at step; cases step
  | some i =>
    rw [hcode] at step
    have hpc : s.pc < code.size := by
      rcases Array.getElem?_eq_some_iff.mp hcode with ⟨h, _⟩; exact h
    have ok := okAt_of_chk hchk hpc
    simp only [okAt, hcode] at ok
    cases i
    case readBit d =>
      dsimp only at step
      cases step
      refine ⟨?_, by simpa [setReg] using hmem⟩
      have := regs_setReg (A := certAt cert dflt s.pc) (d := d) (a := none)
        (v := .word (if b then 1 else 0)) hreg (regOK_none_word _)
      simpa [setReg] using regs_mono ok this
    all_goals
      dsimp only at step
      first
        | (cases step; done)
        | (simp only [registerResult] at step; split at step <;> cases step; done)
        | (split at step <;> cases step; done)
        | (split at step <;> (try simp only [registerResult] at step) <;> (try split at step) <;>
            cases step; done)

public theorem inv_steps (hchk : chk code cert dflt M C = true)
    (consts : ∀ q ∈ C, ((q : ℚ) : ℝ) ∈ L) (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ L)
    {tape : BitTape} {s s' : MachineState w} {c k c' : ℕ}
    (run : Steps (machineStep code) tape s c k s' c') (hinv : Inv L cert dflt M s) :
    Inv L cert dflt M s' := by
  induction run with
  | refl => exact hinv
  | next h _ ih => exact ih (inv_next hchk consts words hinv h)
  | read h _ ih => exact ih (inv_read hchk hinv h _)

public theorem reals_of_inv {D : ℕ} (hb : bounded cert dflt M D = true) {s : MachineState w}
    (hinv : Inv L cert dflt M s) : s.store.Reals ⊆ Adm L D := by
  obtain ⟨hreg, hmem⟩ := hinv
  simp only [bounded, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rintro x (⟨r, hr⟩ | ⟨a, ha⟩)
  · obtain ⟨d, hd, hx⟩ := hreg r x hr
    have hA : certAt cert dflt s.pc ∈ dflt :: cert.toList := by
      simp only [certAt, Array.getD_eq_getD_getElem?, List.mem_cons]
      cases h : cert[s.pc]? with
      | none => exact .inl rfl
      | some A => exact .inr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
    have hle := hb.2 _ hA r (List.mem_finRange r)
    rw [hd] at hle
    simp only [leO, decide_eq_true_eq] at hle
    exact Adm.mono L hle hx
  · exact Adm.mono L hb.1 (hmem a x ha)

end Sound

public def joinO : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

public def Abs.join (A B : Abs) : Abs := (List.finRange 8).map fun r ↦ joinO (A.get r) (B.get r)

public def bot : Abs := List.replicate 8 none

public def succs (code : Program) (M : ℕ) (A : Abs) (pc : ℕ) : List (ℕ × Abs) :=
  match code[pc]? with
  | none => []
  | some i =>
    match i with
    | .jump t => [(t, A)]
    | .branch _ z nz => [(z, A), (nz, A)]
    | .returnFinite _ | .returnInfinity => []
    | .store .. => [(pc + 1, A)]
    | _ => [(pc + 1, xfer M A i)]

public def pass (code : Program) (M : ℕ) (cert : Array Abs) : Array Abs :=
  (List.range code.size).foldl (fun c pc ↦
    (succs code M (c.getD pc bot) pc).foldl (fun c (t, B) ↦
      if t < c.size then c.set! t ((c.getD t bot).join B) else c) c) cert

public def infer (code : Program) (M : ℕ) (entry : Abs) (n : ℕ) : Array Abs :=
  let init := (Array.replicate (code.size + 1) bot).set! 0 entry
  (List.range n).foldl (fun c _ ↦ pass code M c) init

end UDG.Ram.BaseNPDepth

namespace UDG.Ram.BaseNPDepth

open UDG.Ram BaselineAudit

public def siCode : Program := smallInside74.toProgram

public def siEntry : Abs := List.replicate 8 (some 2)

public def siCert : Array Abs := #[
[some 2, some 2, some 2, some 2, some 2, some 2, some 2, some 2],
[some 2, some 2, some 2, some 2, some 2, some 2, some 2, none],
[none, some 2, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, some 2, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 2, some 2, some 2, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[some 2, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 2, some 4, none, none],
[none, none, some 2, some 2, some 2, some 4, none, none],
[none, none, some 2, some 2, some 2, some 2, none, none],
[none, none, some 2, some 2, some 3, some 2, none, none],
[none, none, some 2, some 2, some 4, some 2, none, none],
[none, none, some 2, some 2, some 4, some 3, none, none],
[none, none, some 2, some 2, some 4, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, none, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, some 2, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, some 0, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none],
[none, none, none, some 2, some 5, some 4, none, none]]

public def siTop : Abs := List.replicate 8 (some 5)

public theorem si_chk : chk siCode siCert siTop 2 [1] = true := by decide +kernel

public theorem si_bounded : bounded siCert siTop 2 5 = true := by decide +kernel

public theorem si_entry : (certAt siCert siTop 0) = siEntry := by decide +kernel

public theorem smallInside74_reals_bounded {w : ℕ} {L : Set ℝ} (one : ((1 : ℚ) : ℝ) ∈ L)
    (words : ∀ k : ℕ, k < 2 ^ w → (k : ℝ) ∈ L) {s : MachineState w} (hpc : s.pc = 0)
    (hs : s.store.Reals ⊆ Adm L 2) {tape : BitTape} {s' : MachineState w} {c k c' : ℕ}
    (run : Steps (machineStep siCode) tape s c k s' c') : s'.store.Reals ⊆ Adm L 5 := by
  have consts : ∀ q ∈ [(1 : ℚ)], ((q : ℚ) : ℝ) ∈ L := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact one
  have hinv : Inv L siCert siTop 2 s := by
    refine ⟨?_, fun a x hx ↦ hs (.inr ⟨a, hx⟩)⟩
    intro r x hx
    refine ⟨2, ?_, hs (.inl ⟨r, hx⟩)⟩
    rw [hpc, si_entry]
    fin_cases r <;> rfl
  exact reals_of_inv si_bounded (inv_steps si_chk consts words run hinv)

public def negCode : Program := #[.load .real 0 1, .realBinary .add 0 0 0, .store 1 0]

public theorem neg_rejected :
    chk negCode #[bot, [some 0, none, none, none, none, none, none, none],
      [some 1, none, none, none, none, none, none, none], bot] bot 0 [] = false := by decide +kernel

public theorem neg_rejected_one :
    chk negCode #[bot, [some 1, none, none, none, none, none, none, none],
      [some 2, none, none, none, none, none, none, none], bot] bot 1 [] = false := by decide +kernel

end UDG.Ram.BaseNPDepth

#print axioms UDG.Ram.BaseNPDepth.inv_steps
#print axioms UDG.Ram.BaseNPDepth.reals_of_inv
#print axioms UDG.Ram.BaseNPDepth.si_chk
#print axioms UDG.Ram.BaseNPDepth.smallInside74_reals_bounded
#print axioms UDG.Ram.BaseNPDepth.neg_rejected
