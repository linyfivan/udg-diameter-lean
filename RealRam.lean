module

public import BaselineSpec
public import RamRun
public import RealRamPrimitives

namespace UDG.Ram

public abbrev Register := Fin 8

public inductive CellTag
  | word | real

private def matchesTag {w : ℕ} : CellTag → Value w → Bool
  | .word, .word _ | .real, .real _ => true
  | _, _ => false

public inductive Instruction
  | wordConst (dst : Register) (value : ℕ)
  | realConst (dst : Register) (value : ℚ)
  | wordBinary (op : WordBinaryOp) (dst left right : Register)
  | wordNot (dst src : Register)
  | realBinary (op : RealBinaryOp) (dst left right : Register)
  | realUnary (op : RealUnaryOp) (dst src : Register)
  | wordToReal (dst src : Register)
  | realToWord (dst src : Register)
  | load (tag : CellTag) (dst address : Register)
  | store (address src : Register)
  | jump (target : ℕ)
  | branch (test : Register) (ifZero ifNonzero : ℕ)
  | readBit (dst : Register)
  | returnFinite (src : Register)
  | returnInfinity

public abbrev Program := Array Instruction

public def wordWidth (multiplier n : ℕ) : ℕ := multiplier * Nat.clog 2 (n + 2)

public structure MachineState (w : ℕ) where
  pc : ℕ
  reg : Register → Option (Value w)
  memory : BitVec w → Option (Value w)

public def initialState {n : ℕ} (w : ℕ) (point : Spec.Input n) : Option (MachineState w) :=
  if 2 * n < 2 ^ w then
    let memory : BitVec w → Option (Value w) := fun address ↦
      let a := address.toNat
      if a = 0 then some (.word (BitVec.ofNat w n)) else
        let i := (a - 1) / 2
        if hi : i < n then
          if (a - 1) % 2 = 0 then some (.real (point ⟨i, hi⟩).1)
          else some (.real (point ⟨i, hi⟩).2)
        else none
    some { pc := 0, reg := fun _ ↦ none, memory }
  else none

private def setReg {w : ℕ} (s : MachineState w) (dst : Register) (v : Value w) : MachineState w :=
  { s with pc := s.pc + 1, reg := fun i ↦ if i = dst then some v else s.reg i }

private def registerResult {w : ℕ} (s : MachineState w) (dst : Register)
    (result : Option (Value w)) : Action (MachineState w) (ℕ∞) :=
  match result with
  | none => .fault
  | some v => .next (setReg s dst v)

public noncomputable def machineStep {w : ℕ} (code : Program) (s : MachineState w) :
    Action (MachineState w) (ℕ∞) :=
  match code[s.pc]? with
  | none => .fault
  | some inst => match inst with
    | .wordConst dst c =>
      if c < 2 ^ w then .next (setReg s dst (.word (BitVec.ofNat w c))) else .fault
    | .realConst dst c => .next (setReg s dst (.real (c : ℝ)))
    | .wordBinary op dst x y =>
      registerResult s dst (do evalWordBinary op (← s.reg x) (← s.reg y))
    | .wordNot dst src => registerResult s dst ((s.reg src).bind evalWordNot)
    | .realBinary op dst x y =>
      registerResult s dst (do evalRealBinary op (← s.reg x) (← s.reg y))
    | .realUnary op dst src => registerResult s dst ((s.reg src).bind (evalRealUnary op))
    | .wordToReal dst src => registerResult s dst ((s.reg src).bind evalWordToReal)
    | .realToWord dst src => registerResult s dst ((s.reg src).bind evalRealToWord)
    | .load tag dst address => match s.reg address with
      | some (.word a) => registerResult s dst ((s.memory a).filter (matchesTag tag))
      | _ => .fault
    | .store address src => match s.reg address, s.reg src with
      | some (.word a), some v =>
        let memory := fun i ↦ if i = a then some v else s.memory i
        .next { s with pc := s.pc + 1, memory }
      | _, _ => .fault
    | .jump target => .next { s with pc := target }
    | .branch test ifZero ifNonzero => match s.reg test with
      | some (.word b) => .next { s with pc := if b = 0 then ifZero else ifNonzero }
      | _ => .fault
    | .readBit dst => .readBit fun b ↦ setReg s dst (.word (if b then 1 else 0))
    | .returnFinite src => match s.reg src with
      | some (.word d) => .ret (d.toNat : ℕ∞)
      | _ => .fault
    | .returnInfinity => .ret ⊤

end UDG.Ram
