module

public import LowerArcMergeSpanRamAudit

namespace BaselineAudit

open UDG.Ram Set

private theorem arcSpanWord_ne {w a b : ℕ} (aFits : a < 2 ^ w) (bFits : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro collision
  apply h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aFits, Nat.mod_eq_of_lt bFits]
    using congrArg BitVec.toNat collision

public theorem writeArcSpanRecords_preserves {w endpoint center s : ℕ}
    {memory : BitVec w → Option (Value w)} (pieces : List (ℝ × (ℝ × ℝ)))
    (endFits : endpoint + pieces.length ≤ 2 ^ w) (centerFits : center + 2 * pieces.length ≤ 2 ^ w)
    (sFits : s < 2 ^ w)
    (awayEnds : s ∉ Ico endpoint (endpoint + pieces.length))
    (awayCenters : s ∉ Ico center (center + 2 * pieces.length)) :
    writeArcSpanRecords endpoint center memory pieces (BitVec.ofNat w s) = memory (BitVec.ofNat w s) := by
  induction pieces generalizing endpoint center memory with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨stop, a, b⟩
    simp only [List.length_cons] at endFits centerFits awayEnds awayCenters
    let staged : BitVec w → Option (Value w) := fun addr ↦
      if addr = BitVec.ofNat w (center + 1) then some (.real b)
      else if addr = BitVec.ofNat w center then some (.real a)
      else if addr = BitVec.ofNat w endpoint then some (.real stop) else memory addr
    have endNe : s ≠ endpoint := by
      rintro rfl
      exact awayEnds ⟨by omega, by omega⟩
    have centerNe : s ≠ center := by
      rintro rfl
      exact awayCenters ⟨by omega, by omega⟩
    have yNe : s ≠ center + 1 := by
      rintro rfl
      exact awayCenters ⟨by omega, by omega⟩
    have tailEnds : s ∉ Ico (endpoint + 1) (endpoint + 1 + tail.length) := by
      intro h
      exact awayEnds ⟨by have := h.1; omega, by have := h.2; omega⟩
    have tailCenters : s ∉ Ico (center + 2) (center + 2 + 2 * tail.length) := by
      intro h
      exact awayCenters ⟨by have := h.1; omega, by have := h.2; omega⟩
    change writeArcSpanRecords (endpoint + 1) (center + 2) staged tail (BitVec.ofNat w s) = _
    rw [ih (by omega) (by omega) tailEnds tailCenters]
    simp [staged, arcSpanWord_ne sFits (by omega : endpoint < 2 ^ w) endNe,
      arcSpanWord_ne sFits (by omega : center < 2 ^ w) centerNe,
      arcSpanWord_ne sFits (by omega : center + 1 < 2 ^ w) yNe]

public theorem writeArcSpanRecords_get {w endpoint center : ℕ}
    {memory : BitVec w → Option (Value w)} (pieces : List (ℝ × (ℝ × ℝ)))
    (endFits : endpoint + pieces.length ≤ 2 ^ w) (centerFits : center + 2 * pieces.length ≤ 2 ^ w)
    (separate : Disjoint (Ico endpoint (endpoint + pieces.length)) (Ico center (center + 2 * pieces.length)))
    (i : ℕ) (inside : i < pieces.length) :
    let after := writeArcSpanRecords endpoint center memory pieces
    after (BitVec.ofNat w (endpoint + i)) = some (.real pieces[i].1) ∧
    after (BitVec.ofNat w (center + 2 * i)) = some (.real pieces[i].2.1) ∧
    after (BitVec.ofNat w (center + 2 * i + 1)) = some (.real pieces[i].2.2) := by
  induction pieces generalizing endpoint center memory i with
  | nil => simp at inside
  | cons head tail ih =>
    rcases head with ⟨stop, a, b⟩
    simp only [List.length_cons] at endFits centerFits separate inside
    let staged : BitVec w → Option (Value w) := fun addr ↦
      if addr = BitVec.ofNat w (center + 1) then some (.real b)
      else if addr = BitVec.ofNat w center then some (.real a)
      else if addr = BitVec.ofNat w endpoint then some (.real stop) else memory addr
    have endSafe : endpoint + 1 + tail.length ≤ 2 ^ w := by omega
    have centerSafe : center + 2 + 2 * tail.length ≤ 2 ^ w := by omega
    have endInside (s : ℕ) (h : s ∈ Ico (endpoint + 1) (endpoint + 1 + tail.length)) :
        s ∈ Ico endpoint (endpoint + (tail.length + 1)) :=
      ⟨by have := h.1; omega, by have := h.2; omega⟩
    have centerInside (s : ℕ) (h : s ∈ Ico (center + 2) (center + 2 + 2 * tail.length)) :
        s ∈ Ico center (center + 2 * (tail.length + 1)) :=
      ⟨by have := h.1; omega, by have := h.2; omega⟩
    have tailSeparate : Disjoint (Ico (endpoint + 1) (endpoint + 1 + tail.length))
        (Ico (center + 2) (center + 2 + 2 * tail.length)) :=
      separate.mono endInside centerInside
    cases i with
    | zero =>
      have rootEnd : endpoint ∈ Ico endpoint (endpoint + (tail.length + 1)) := ⟨by omega, by omega⟩
      have rootX : center ∈ Ico center (center + 2 * (tail.length + 1)) := ⟨by omega, by omega⟩
      have rootY : center + 1 ∈ Ico center (center + 2 * (tail.length + 1)) := ⟨by omega, by omega⟩
      have ex : endpoint ≠ center := fun eq ↦ disjoint_left.mp separate rootEnd (eq ▸ rootX)
      have ey : endpoint ≠ center + 1 := fun eq ↦ disjoint_left.mp separate rootEnd (eq ▸ rootY)
      have unchanged (s : ℕ) (sf : s < 2 ^ w)
          (he : s ∉ Ico (endpoint + 1) (endpoint + 1 + tail.length))
          (hc : s ∉ Ico (center + 2) (center + 2 + 2 * tail.length)) :
          writeArcSpanRecords (endpoint + 1) (center + 2) staged tail (BitVec.ofNat w s) = staged (BitVec.ofNat w s) :=
        writeArcSpanRecords_preserves tail endSafe centerSafe sf he hc
      have endCell := unchanged endpoint (by omega) (fun h ↦ by have := h.1; omega)
        (fun h ↦ disjoint_left.mp separate rootEnd (centerInside _ h))
      have xCell := unchanged center (by omega)
        (fun h ↦ disjoint_left.mp separate (endInside _ h) rootX) (fun h ↦ by have := h.1; omega)
      have yCell := unchanged (center + 1) (by omega)
        (fun h ↦ disjoint_left.mp separate (endInside _ h) rootY) (fun h ↦ by have := h.1; omega)
      change writeArcSpanRecords (endpoint + 1) (center + 2) staged tail (BitVec.ofNat w endpoint) = some (.real stop) ∧
        writeArcSpanRecords (endpoint + 1) (center + 2) staged tail (BitVec.ofNat w center) = some (.real a) ∧
        writeArcSpanRecords (endpoint + 1) (center + 2) staged tail (BitVec.ofNat w (center + 1)) = some (.real b)
      rw [endCell, xCell, yCell]
      simp [staged, arcSpanWord_ne (by omega : endpoint < 2 ^ w) (by omega : center < 2 ^ w) ex,
        arcSpanWord_ne (by omega : endpoint < 2 ^ w) (by omega : center + 1 < 2 ^ w) ey,
        arcSpanWord_ne (by omega : center < 2 ^ w) (by omega : center + 1 < 2 ^ w) (by omega)]
    | succ j =>
      have readBack := ih (endpoint := endpoint + 1) (center := center + 2) (memory := staged)
        endSafe centerSafe tailSeparate j (by omega)
      simpa [writeArcSpanRecords, staged, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using readBack

#print axioms writeArcSpanRecords_preserves
#print axioms writeArcSpanRecords_get

end BaselineAudit
