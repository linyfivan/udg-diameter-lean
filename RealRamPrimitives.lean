module

public import Mathlib

namespace UDG.Ram

public inductive Value (w : ℕ) where
  | word (value : BitVec w)
  | real (value : ℝ)

public inductive WordBinaryOp where
  | add | sub | mul | div | rem
  | and | or | xor
  | shiftLeft | shiftRight
  | eq | lt | le

public inductive RealBinaryOp where
  | add | sub | mul | div
  | eq | lt | le

public inductive RealUnaryOp where
  | sqrt | floor

@[expose] public def comparisonWord (w : ℕ) (result : Bool) : Value w :=
  .word (if result then 1 else 0)

@[expose] public def evalWordBinary {w : ℕ} (op : WordBinaryOp) :
    Value w → Value w → Option (Value w)
  | .word lhs, .word rhs =>
    match op with
    | .add => some (.word (lhs + rhs))
    | .sub => some (.word (lhs - rhs))
    | .mul => some (.word (lhs * rhs))
    | .div => if rhs = 0 then none else some (.word (lhs.udiv rhs))
    | .rem => if rhs = 0 then none else some (.word (lhs.umod rhs))
    | .and => some (.word (lhs.and rhs))
    | .or => some (.word (lhs.or rhs))
    | .xor => some (.word (lhs.xor rhs))
    | .shiftLeft =>
      if rhs.toNat < w then some (.word (lhs.shiftLeft rhs.toNat)) else none
    | .shiftRight =>
      if rhs.toNat < w then some (.word (lhs.ushiftRight rhs.toNat)) else none
    | .eq => some (comparisonWord w (lhs == rhs))
    | .lt => some (comparisonWord w (lhs.ult rhs))
    | .le => some (comparisonWord w (lhs.ule rhs))
  | _, _ => none

@[expose] public def evalWordNot {w : ℕ} : Value w → Option (Value w)
  | .word value => some (.word value.not)
  | .real _ => none

@[expose] public noncomputable def evalRealBinary {w : ℕ} (op : RealBinaryOp) :
    Value w → Value w → Option (Value w)
  | .real lhs, .real rhs =>
    match op with
    | .add => some (.real (lhs + rhs))
    | .sub => some (.real (lhs - rhs))
    | .mul => some (.real (lhs * rhs))
    | .div => if rhs = 0 then none else some (.real (lhs / rhs))
    | .eq => some (comparisonWord w (decide (lhs = rhs)))
    | .lt => some (comparisonWord w (decide (lhs < rhs)))
    | .le => some (comparisonWord w (decide (lhs ≤ rhs)))
  | _, _ => none

@[expose] public noncomputable def evalRealUnary {w : ℕ} (op : RealUnaryOp) :
    Value w → Option (Value w)
  | .real value =>
    match op with
    | .sqrt => if 0 ≤ value then some (.real (Real.sqrt value)) else none
    | .floor => some (.real (Int.floor value : ℝ))
  | .word _ => none

@[expose] public noncomputable def evalWordToReal {w : ℕ} : Value w → Option (Value w)
  | .word value => some (.real (value.toNat : ℝ))
  | .real _ => none

@[expose] public noncomputable def evalRealToWord {w : ℕ} : Value w → Option (Value w)
  | .real value =>
    let integer := Int.floor value
    if (integer : ℝ) = value ∧ 0 ≤ integer ∧ integer.toNat < 2 ^ w then
      some (.word (BitVec.ofNat w integer.toNat))
    else
      none
  | .word _ => none

end UDG.Ram
