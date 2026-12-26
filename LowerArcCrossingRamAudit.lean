module

public import LowerArcIntersectionAudit
public import RedBlueArcRamAudit

namespace BaselineAudit

open UDG.Ram

private def thenInstructions : List Instruction → Stmt → Stmt
  | [], tail => tail
  | i :: rest, tail => .seq (.prim i) (thenInstructions rest tail)

private def rejectCrossing : Stmt := .prim (.wordConst 0 0)

private def testSeparation : Stmt :=
  thenInstructions
    [.realBinary .sub 5 3 1, .realBinary .mul 5 5 5,
     .realBinary .sub 6 4 2, .realBinary .mul 6 6 6,
     .realBinary .add 5 5 6, .realConst 6 4, .realBinary .mul 7 6 0]
    (.prim (.realBinary .le 7 5 7))

private def crossingScale : Stmt :=
  thenInstructions
    [.realBinary .div 6 5 6, .realBinary .sub 6 0 6, .realBinary .div 6 6 5]
    (.prim (.realUnary .sqrt 5 6))

private def crossingOrdinate : Stmt :=
  thenInstructions
    [.realConst 6 (1 / 2), .realBinary .sub 0 3 1, .realBinary .mul 0 0 5,
     .realBinary .add 7 2 4, .realBinary .mul 7 7 6]
    (.prim (.realBinary .sub 7 7 0))

private def acceptCrossing : Stmt :=
  thenInstructions
    [.realBinary .sub 0 4 2, .realBinary .mul 5 0 5, .realBinary .add 0 1 3,
     .realBinary .mul 0 0 6, .realBinary .add 5 0 5]
    (.prim (.wordConst 0 1))

private def testOrdinates : Stmt :=
  thenInstructions [.realBinary .le 0 7 2]
    (.ite 0 rejectCrossing
      (thenInstructions [.realBinary .le 0 7 4] (.ite 0 rejectCrossing acceptCrossing)))

public def lowerArcCrossingRam : Stmt :=
  thenInstructions [.realBinary .lt 7 1 3]
    (.ite 7 rejectCrossing
      (.seq testSeparation (.ite 7 rejectCrossing
        (.seq crossingScale (.seq crossingOrdinate testOrdinates)))))

@[expose] public noncomputable def lowerArcCrossingRamCost (R a b c e : ℝ) : ℕ :=
  if a < c then
    let q := (c - a) ^ 2 + (e - b) ^ 2
    if q ≤ 4 * R then
      let t := Real.sqrt ((R - q / 4) / q)
      let y := (b + e) / 2 - (c - a) * t
      if y ≤ b then if y ≤ e then 31 else 27 else 25
    else 13
  else 4

@[expose] public def lowerArcCrossingRamOutput {w : ℕ} (out : Store w) : Option (ℝ × ℝ) :=
  match out.reg 0, out.reg 5, out.reg 7 with
  | some (.word flag), some (.real x), some (.real y) =>
    if flag = 0 then none else some (x, y)
  | _, _, _ => none

private theorem oneWordNeZero {w : ℕ} (width : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro h
  have eq := congrArg BitVec.toNat h
  change 1 % 2 ^ w = 0 at eq
  rw [Nat.mod_eq_of_lt width] at eq
  contradiction

private theorem zeroTagOutput {w : ℕ} {out : Store w}
    (tag : out.reg 0 = some (.word 0)) : lowerArcCrossingRamOutput out = none := by
  unfold lowerArcCrossingRamOutput
  rw [tag]
  split <;> simp_all

private theorem rejectCrossing_run {w : ℕ} (σ : Store w) (tape : BitTape) (cursor : ℕ) :
    let out := σ.writeWord 0 0
    Exec tape rejectCrossing σ cursor 1 (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧ lowerArcCrossingRamOutput out = none ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  refine ⟨Exec.wordConst 0 (Nat.two_pow_pos w), by simp, zeroTagOutput (by simp), ?_⟩
  simp [Store.writeWord]

private theorem testSeparation_run {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {R a b c e : ℝ} (radius : σ.reg 0 = some (.real R))
    (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e)) :
    let q := (c - a) ^ 2 + (e - b) ^ 2
    ∃ out : Store w, Exec tape testSeparation σ cursor 8 (.normal out cursor) ∧
      out.reg 5 = some (.real q) ∧ out.reg 6 = some (.real 4) ∧
      out.reg 7 = some (comparisonWord w (decide (q ≤ 4 * R))) ∧
      out.reg 0 = σ.reg 0 ∧ out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let d := c - a
  let k := e - b
  let q := d ^ 2 + k ^ 2
  let s₁ := σ.writeRegisterValue 5 (.real d)
  let s₂ := s₁.writeRegisterValue 5 (.real (d ^ 2))
  let s₃ := s₂.writeRegisterValue 6 (.real k)
  let s₄ := s₃.writeRegisterValue 6 (.real (k ^ 2))
  let s₅ := s₄.writeRegisterValue 5 (.real q)
  let s₆ := s₅.writeRegisterValue 6 (.real 4)
  let s₇ := s₆.writeRegisterValue 7 (.real (4 * R))
  let out := s₇.writeRegisterValue 7 (comparisonWord w (decide (q ≤ 4 * R)))
  have step₁ : Exec tape (.prim (.realBinary .sub 5 3 1)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.realBinaryValue .sub 5 3 1 cx ax rfl
  have step₂ : Exec tape (.prim (.realBinary .mul 5 5 5)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .mul 5 5 5 (a := d) (b := d) (by simp [s₁]) (by simp [s₁])
      (by simp [evalRealBinary, pow_two])
  have step₃ : Exec tape (.prim (.realBinary .sub 6 4 2)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .sub 6 4 2
      (by simp [s₂, s₁, Store.writeRegisterValue, ey])
      (by simp [s₂, s₁, Store.writeRegisterValue, by₀]) rfl
  have step₄ : Exec tape (.prim (.realBinary .mul 6 6 6)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.realBinaryValue .mul 6 6 6 (a := k) (b := k) (by simp [s₃]) (by simp [s₃])
      (by simp [evalRealBinary, pow_two])
  have step₅ : Exec tape (.prim (.realBinary .add 5 5 6)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.realBinaryValue .add 5 5 6 (a := d ^ 2) (b := k ^ 2)
      (by simp [s₄, s₃, s₂, Store.writeRegisterValue]) (by simp [s₄]) rfl
  have step₆ : Exec tape (.prim (.realConst 6 4)) s₅ cursor 1 (.normal s₆ cursor) := by
    simpa [s₆] using (Exec.realConstant (σ := s₅) (tape := tape) (cursor := cursor) 6 4)
  have step₇ : Exec tape (.prim (.realBinary .mul 7 6 0)) s₆ cursor 1 (.normal s₇ cursor) :=
    Exec.realBinaryValue .mul 7 6 0 (a := 4) (b := R) (by simp [s₆])
      (by simp [s₆, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, radius]) rfl
  have step₈ : Exec tape (.prim (.realBinary .le 7 5 7)) s₇ cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .le 7 5 7 (a := q) (b := 4 * R)
      (by simp [s₇, s₆, s₅, Store.writeRegisterValue]) (by simp [s₇]) rfl
  have run : Exec tape testSeparation σ cursor 8 (.normal out cursor) :=
    Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃ (Exec.seqNormal step₄
      (Exec.seqNormal step₅ (Exec.seqNormal step₆ (Exec.seqNormal step₇ step₈))))))
  exact ⟨out, run, by simp [out, s₇, s₆, s₅, Store.writeRegisterValue, q, d, k],
    by simp [out, s₇, s₆, Store.writeRegisterValue], by simp [out, q, d, k],
    by simp [out, s₇, s₆, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue]⟩

private theorem crossingScale_run {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {R q : ℝ} (radius : σ.reg 0 = some (.real R)) (dist : σ.reg 5 = some (.real q))
    (four : σ.reg 6 = some (.real 4)) (pos : 0 < q) (radNonneg : 0 ≤ (R - q / 4) / q) :
    ∃ out : Store w, Exec tape crossingScale σ cursor 4 (.normal out cursor) ∧
      out.reg 5 = some (.real (Real.sqrt ((R - q / 4) / q))) ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let rad := (R - q / 4) / q
  let s₁ := σ.writeRegisterValue 6 (.real (q / 4))
  let s₂ := s₁.writeRegisterValue 6 (.real (R - q / 4))
  let s₃ := s₂.writeRegisterValue 6 (.real rad)
  let out := s₃.writeRegisterValue 5 (.real (Real.sqrt rad))
  have step₁ : Exec tape (.prim (.realBinary .div 6 5 6)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.realBinaryValue .div 6 5 6 dist four (by norm_num [evalRealBinary])
  have step₂ : Exec tape (.prim (.realBinary .sub 6 0 6)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .sub 6 0 6 (a := R) (b := q / 4)
      (by simp [s₁, Store.writeRegisterValue, radius]) (by simp [s₁]) rfl
  have step₃ : Exec tape (.prim (.realBinary .div 6 6 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .div 6 6 5 (a := R - q / 4) (b := q) (by simp [s₂])
      (by simp [s₂, s₁, Store.writeRegisterValue, dist]) (by simp [evalRealBinary, pos.ne', rad])
  have step₄ : Exec tape (.prim (.realUnary .sqrt 5 6)) s₃ cursor 1 (.normal out cursor) :=
    Exec.realUnaryValue .sqrt 5 6 (a := rad) (by simp [s₃]) (by simp [evalRealUnary, rad, radNonneg])
  exact ⟨out, Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃ step₄)),
    by simp [out, rad], by simp [out, s₃, s₂, s₁, Store.writeRegisterValue]⟩

private theorem crossingOrdinate_run {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {a b c e t : ℝ} (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e))
    (scale : σ.reg 5 = some (.real t)) :
    ∃ out : Store w, Exec tape crossingOrdinate σ cursor 6 (.normal out cursor) ∧
      out.reg 5 = some (.real t) ∧ out.reg 6 = some (.real (1 / 2)) ∧
      out.reg 7 = some (.real ((b + e) / 2 - (c - a) * t)) ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let s₁ := σ.writeRegisterValue 6 (.real (1 / 2))
  let s₂ := s₁.writeRegisterValue 0 (.real (c - a))
  let s₃ := s₂.writeRegisterValue 0 (.real ((c - a) * t))
  let s₄ := s₃.writeRegisterValue 7 (.real (b + e))
  let s₅ := s₄.writeRegisterValue 7 (.real ((b + e) / 2))
  let out := s₅.writeRegisterValue 7 (.real ((b + e) / 2 - (c - a) * t))
  have step₁ : Exec tape (.prim (.realConst 6 (1 / 2))) σ cursor 1 (.normal s₁ cursor) := by
    simpa [s₁] using (Exec.realConstant (σ := σ) (tape := tape) (cursor := cursor) 6 (1 / 2))
  have step₂ : Exec tape (.prim (.realBinary .sub 0 3 1)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .sub 0 3 1 (a := c) (b := a)
      (by simp [s₁, Store.writeRegisterValue, cx]) (by simp [s₁, Store.writeRegisterValue, ax]) rfl
  have step₃ : Exec tape (.prim (.realBinary .mul 0 0 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .mul 0 0 5 (a := c - a) (b := t) (by simp [s₂])
      (by simp [s₂, s₁, Store.writeRegisterValue, scale]) rfl
  have step₄ : Exec tape (.prim (.realBinary .add 7 2 4)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.realBinaryValue .add 7 2 4 (a := b) (b := e)
      (by simp [s₃, s₂, s₁, Store.writeRegisterValue, by₀])
      (by simp [s₃, s₂, s₁, Store.writeRegisterValue, ey]) rfl
  have step₅ : Exec tape (.prim (.realBinary .mul 7 7 6)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.realBinaryValue .mul 7 7 6 (a := b + e) (b := 1 / 2) (by simp [s₄])
      (by simp [s₄, s₃, s₂, s₁, Store.writeRegisterValue]) (by simp [evalRealBinary, div_eq_mul_inv])
  have step₆ : Exec tape (.prim (.realBinary .sub 7 7 0)) s₅ cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .sub 7 7 0 (a := (b + e) / 2) (b := (c - a) * t) (by simp [s₅])
      (by simp [s₅, s₄, s₃, Store.writeRegisterValue]) rfl
  exact ⟨out, Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃
    (Exec.seqNormal step₄ (Exec.seqNormal step₅ step₆)))),
    by simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, scale],
    by simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue], by simp [out],
    by simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue]⟩

private theorem acceptCrossing_run {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {a b c e t y : ℝ} (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e))
    (scale : σ.reg 5 = some (.real t)) (half : σ.reg 6 = some (.real (1 / 2)))
    (ord : σ.reg 7 = some (.real y)) (width : 1 < 2 ^ w) :
    ∃ out : Store w, Exec tape acceptCrossing σ cursor 6 (.normal out cursor) ∧
      out.reg 0 = some (.word 1) ∧
      lowerArcCrossingRamOutput out = some ((a + c) / 2 + (e - b) * t, y) ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let s₁ := σ.writeRegisterValue 0 (.real (e - b))
  let s₂ := s₁.writeRegisterValue 5 (.real ((e - b) * t))
  let s₃ := s₂.writeRegisterValue 0 (.real (a + c))
  let s₄ := s₃.writeRegisterValue 0 (.real ((a + c) / 2))
  let s₅ := s₄.writeRegisterValue 5 (.real ((a + c) / 2 + (e - b) * t))
  let out := s₅.writeWord 0 1
  have step₁ : Exec tape (.prim (.realBinary .sub 0 4 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.realBinaryValue .sub 0 4 2 ey by₀ rfl
  have step₂ : Exec tape (.prim (.realBinary .mul 5 0 5)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .mul 5 0 5 (a := e - b) (b := t) (by simp [s₁])
      (by simp [s₁, Store.writeRegisterValue, scale]) rfl
  have step₃ : Exec tape (.prim (.realBinary .add 0 1 3)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .add 0 1 3 (a := a) (b := c)
      (by simp [s₂, s₁, Store.writeRegisterValue, ax])
      (by simp [s₂, s₁, Store.writeRegisterValue, cx]) rfl
  have step₄ : Exec tape (.prim (.realBinary .mul 0 0 6)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.realBinaryValue .mul 0 0 6 (a := a + c) (b := 1 / 2) (by simp [s₃])
      (by simp [s₃, s₂, s₁, Store.writeRegisterValue, half]) (by simp [evalRealBinary, div_eq_mul_inv])
  have step₅ : Exec tape (.prim (.realBinary .add 5 0 5)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.realBinaryValue .add 5 0 5 (a := (a + c) / 2) (b := (e - b) * t) (by simp [s₄])
      (by simp [s₄, s₃, s₂, Store.writeRegisterValue]) rfl
  have step₆ : Exec tape (.prim (.wordConst 0 1)) s₅ cursor 1 (.normal out cursor) :=
    Exec.wordConst 0 width
  refine ⟨out, Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃
    (Exec.seqNormal step₄ (Exec.seqNormal step₅ step₆)))), by simp [out], ?_, ?_⟩
  · have widthPos : w ≠ 0 := by
      intro zero
      subst w
      norm_num at width
    simp [lowerArcCrossingRamOutput, out, s₅, s₄, s₃, s₂, s₁,
      Store.writeRegisterValue, Store.writeWord, ord, widthPos]
  · simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord]

private theorem testOrdinates_run {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {a b c e t y : ℝ} (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e))
    (scale : σ.reg 5 = some (.real t)) (half : σ.reg 6 = some (.real (1 / 2)))
    (ord : σ.reg 7 = some (.real y)) (width : 1 < 2 ^ w) :
    let result := if y ≤ b ∧ y ≤ e then some ((a + c) / 2 + (e - b) * t, y) else none
    let cost := if y ≤ b then if y ≤ e then 10 else 6 else 4
    ∃ out : Store w, Exec tape testOrdinates σ cursor cost (.normal out cursor) ∧
      out.reg 0 = some (comparisonWord w result.isSome) ∧ lowerArcCrossingRamOutput out = result ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let first := σ.writeRegisterValue 0 (comparisonWord w (decide (y ≤ b)))
  let second := first.writeRegisterValue 0 (comparisonWord w (decide (y ≤ e)))
  have test₁ : Exec tape (.prim (.realBinary .le 0 7 2)) σ cursor 1 (.normal first cursor) :=
    Exec.realBinaryValue .le 0 7 2 ord by₀ rfl
  have test₂ : Exec tape (.prim (.realBinary .le 0 7 4)) first cursor 1 (.normal second cursor) :=
    Exec.realBinaryValue .le 0 7 4 (a := y) (b := e)
      (by simp [first, Store.writeRegisterValue, ord]) (by simp [first, Store.writeRegisterValue, ey]) rfl
  have nz := oneWordNeZero width
  by_cases left : y ≤ b
  · have firstTrue : first.reg 0 = some (.word 1) := by simp [first, comparisonWord, left]
    by_cases right : y ≤ e
    · have secondTrue : second.reg 0 = some (.word 1) := by simp [second, comparisonWord, right]
      obtain ⟨out, accept, tag, result, mem, keep₁, keep₂, keep₃, keep₄⟩ :=
        acceptCrossing_run (tape := tape) (cursor := cursor) (σ := second) (a := a) (b := b)
          (c := c) (e := e) (t := t) (y := y)
          (by simp [second, first, Store.writeRegisterValue, ax])
          (by simp [second, first, Store.writeRegisterValue, by₀])
          (by simp [second, first, Store.writeRegisterValue, cx])
          (by simp [second, first, Store.writeRegisterValue, ey])
          (by simp [second, first, Store.writeRegisterValue, scale])
          (by simp [second, first, Store.writeRegisterValue, half])
          (by simp [second, first, Store.writeRegisterValue, ord]) width
      have run : Exec tape testOrdinates σ cursor 10 (.normal out cursor) :=
        Exec.seqNormal test₁ (Exec.iteNonzero firstTrue nz
          (Exec.seqNormal test₂ (Exec.iteNonzero secondTrue nz accept)))
      refine ⟨out, ?_, ?_, ?_, ?_⟩
      · simpa [left, right] using run
      · simp [left, right, tag, comparisonWord]
      · simp [left, right, result]
      · simp [mem, keep₁, keep₂, keep₃, keep₄, second, first, Store.writeRegisterValue]
    · have secondFalse : second.reg 0 = some (.word 0) := by simp [second, comparisonWord, right]
      obtain ⟨reject, _, result, mem, keep₁, keep₂, keep₃, keep₄⟩ := rejectCrossing_run second tape cursor
      let out := second.writeWord 0 0
      have run : Exec tape testOrdinates σ cursor 6 (.normal out cursor) :=
        Exec.seqNormal test₁ (Exec.iteNonzero firstTrue nz
          (Exec.seqNormal test₂ (Exec.iteZeroNormal secondFalse reject)))
      refine ⟨out, ?_, ?_, ?_, ?_⟩
      · simpa [left, right] using run
      · simp [out, left, right, comparisonWord]
      · simpa [out, left, right] using result
      · simpa [out, second, first, Store.writeRegisterValue] using And.intro mem
          (And.intro keep₁ (And.intro keep₂ (And.intro keep₃ keep₄)))
  · have firstFalse : first.reg 0 = some (.word 0) := by simp [first, comparisonWord, left]
    obtain ⟨reject, _, result, mem, keep₁, keep₂, keep₃, keep₄⟩ := rejectCrossing_run first tape cursor
    let out := first.writeWord 0 0
    have run : Exec tape testOrdinates σ cursor 4 (.normal out cursor) :=
      Exec.seqNormal test₁ (Exec.iteZeroNormal firstFalse reject)
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · simpa [left] using run
    · simp [out, left, comparisonWord]
    · simpa [out, left] using result
    · simpa [out, first, Store.writeRegisterValue] using And.intro mem
        (And.intro keep₁ (And.intro keep₂ (And.intro keep₃ keep₄)))

public theorem lowerArcCrossingRam_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {R a b c e : ℝ} (radius : σ.reg 0 = some (.real R)) (ax : σ.reg 1 = some (.real a))
    (by₀ : σ.reg 2 = some (.real b)) (cx : σ.reg 3 = some (.real c))
    (ey : σ.reg 4 = some (.real e)) (width : 1 < 2 ^ w) :
    let result := lowerCircularArcCrossing R a b c e
    let cost := lowerArcCrossingRamCost R a b c e
    ∃ out : Store w, Exec tape lowerArcCrossingRam σ cursor cost (.normal out cursor) ∧
      Steps (machineStep lowerArcCrossingRam.toProgram) tape (σ.at 0) cursor cost
        (out.at lowerArcCrossingRam.size) cursor ∧
      out.reg 0 = some (comparisonWord w result.isSome) ∧ lowerArcCrossingRamOutput out = result ∧
      out.memory = σ.memory ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 4 = σ.reg 4 := by
  let ordered := σ.writeRegisterValue 7 (comparisonWord w (decide (a < c)))
  have testOrder : Exec tape (.prim (.realBinary .lt 7 1 3)) σ cursor 1 (.normal ordered cursor) :=
    Exec.realBinaryValue .lt 7 1 3 ax cx rfl
  have compile {out : Store w} {cost : ℕ}
      (run : Exec tape lowerArcCrossingRam σ cursor cost (.normal out cursor)) :
      Steps (machineStep lowerArcCrossingRam.toProgram) tape (σ.at 0) cursor cost
        (out.at lowerArcCrossingRam.size) cursor := by
    simpa [Reaches] using run.compile_correct lowerArcCrossingRam.toProgram 0 lowerArcCrossingRam.contains_toProgram
  have nz := oneWordNeZero width
  by_cases order : a < c
  · have orderTrue : ordered.reg 7 = some (.word 1) := by simp [ordered, comparisonWord, order]
    let q := (c - a) ^ 2 + (e - b) ^ 2
    obtain ⟨separated, testClose, dist, four, close, radius', mem₂, keep₁, keep₂, keep₃, keep₄⟩ :=
      testSeparation_run (tape := tape) (cursor := cursor) (σ := ordered) (R := R) (a := a)
        (b := b) (c := c) (e := e) (by simp [ordered, Store.writeRegisterValue, radius])
        (by simp [ordered, Store.writeRegisterValue, ax])
        (by simp [ordered, Store.writeRegisterValue, by₀])
        (by simp [ordered, Store.writeRegisterValue, cx])
        (by simp [ordered, Store.writeRegisterValue, ey])
    change separated.reg 5 = some (.real q) at dist
    change separated.reg 7 = some (comparisonWord w (decide (q ≤ 4 * R))) at close
    by_cases near : q ≤ 4 * R
    · have closeTrue : separated.reg 7 = some (.word 1) := by simpa [comparisonWord, near] using close
      obtain ⟨pos, radNonneg⟩ := lowerCircularArcCrossing_guards order (show _ ≤ _ from near)
      let t := Real.sqrt ((R - q / 4) / q)
      let y := (b + e) / 2 - (c - a) * t
      obtain ⟨rooted, computeScale, scale, mem₃, keep₁', keep₂', keep₃', keep₄'⟩ :=
        crossingScale_run (tape := tape) (cursor := cursor) (σ := separated) (q := q) (R := R)
          (by simp [radius', ordered, Store.writeRegisterValue, radius]) dist four pos radNonneg
      change rooted.reg 5 = some (.real t) at scale
      obtain ⟨candidate, computeY, scale', half, ord, mem₄, keep₁'', keep₂'', keep₃'', keep₄''⟩ :=
        crossingOrdinate_run (tape := tape) (cursor := cursor) (σ := rooted) (a := a) (b := b) (c := c)
          (e := e) (t := t) (by simp [keep₁', keep₁, ordered, Store.writeRegisterValue, ax])
          (by simp [keep₂', keep₂, ordered, Store.writeRegisterValue, by₀])
          (by simp [keep₃', keep₃, ordered, Store.writeRegisterValue, cx])
          (by simp [keep₄', keep₄, ordered, Store.writeRegisterValue, ey]) scale
      change candidate.reg 7 = some (.real y) at ord
      obtain ⟨out, testY, tag, output, mem₅, keep₁''', keep₂''', keep₃''', keep₄'''⟩ :=
        testOrdinates_run (tape := tape) (cursor := cursor) (σ := candidate) (a := a) (b := b) (c := c)
          (e := e) (t := t) (y := y) (by simp [keep₁'', keep₁', keep₁, ordered, Store.writeRegisterValue, ax])
          (by simp [keep₂'', keep₂', keep₂, ordered, Store.writeRegisterValue, by₀])
          (by simp [keep₃'', keep₃', keep₃, ordered, Store.writeRegisterValue, cx])
          (by simp [keep₄'', keep₄', keep₄, ordered, Store.writeRegisterValue, ey]) scale' half ord width
      let testCost := if y ≤ b then if y ≤ e then 10 else 6 else 4
      have run : Exec tape lowerArcCrossingRam σ cursor (21 + testCost) (.normal out cursor) := by
        rw [show 21 + testCost = 1 + ((8 + ((4 + (6 + testCost)) + 1)) + 1) by omega]
        exact Exec.seqNormal testOrder (Exec.iteNonzero orderTrue nz (Exec.seqNormal testClose
          (Exec.iteNonzero closeTrue nz (Exec.seqNormal computeScale (Exec.seqNormal computeY testY)))))
      have costs : lowerArcCrossingRamCost R a b c e = 21 + testCost := by
        unfold lowerArcCrossingRamCost
        rw [ite_eq_left order]
        change (if q ≤ 4 * R then if y ≤ b then if y ≤ e then 31 else 27 else 25 else 13) = _
        rw [ite_eq_left near]
        by_cases lb : y ≤ b <;> by_cases rb : y ≤ e <;> simp [testCost, lb, rb]
      have result : lowerCircularArcCrossing R a b c e =
          if y ≤ b ∧ y ≤ e then some ((a + c) / 2 + (e - b) * t, y) else none := by
        unfold lowerCircularArcCrossing
        rw [ite_eq_left order]
        change (if q ≤ 4 * R then if y ≤ b ∧ y ≤ e then some ((a + c) / 2 + (e - b) * t, y)
          else none else none) = _
        rw [ite_eq_left near]
      exact ⟨out, by simpa [costs] using run, by simpa [costs] using compile run,
        by simpa [result] using tag, by simpa [result] using output,
        by simp [mem₅, mem₄, mem₃, mem₂, keep₁''', keep₂''', keep₃''', keep₄''', keep₁'', keep₂'',
          keep₃'', keep₄'', keep₁', keep₂', keep₃', keep₄', keep₁, keep₂, keep₃, keep₄, ordered,
          Store.writeRegisterValue]⟩
    · have closeFalse : separated.reg 7 = some (.word 0) := by simpa [comparisonWord, near] using close
      obtain ⟨reject, _, output, mem₃, keep₁', keep₂', keep₃', keep₄'⟩ :=
        rejectCrossing_run separated tape cursor
      let out := separated.writeWord 0 0
      have run : Exec tape lowerArcCrossingRam σ cursor 13 (.normal out cursor) :=
        Exec.seqNormal testOrder (Exec.iteNonzero orderTrue nz
          (Exec.seqNormal testClose (Exec.iteZeroNormal closeFalse reject)))
      have costs : lowerArcCrossingRamCost R a b c e = 13 := by
        simp [lowerArcCrossingRamCost, order, near, q]
      have result : lowerCircularArcCrossing R a b c e = none := by
        simp [lowerCircularArcCrossing, order, near, q]
      exact ⟨out, by simpa [costs] using run, by simpa [costs] using compile run,
        by simp [out, result, comparisonWord], by simpa [out, result] using output,
        by simpa [out, mem₂, keep₁, keep₂, keep₃, keep₄, ordered, Store.writeRegisterValue] using
          And.intro mem₃ (And.intro keep₁' (And.intro keep₂' (And.intro keep₃' keep₄')))⟩
  · have orderFalse : ordered.reg 7 = some (.word 0) := by simp [ordered, comparisonWord, order]
    obtain ⟨reject, _, output, mem, keep₁, keep₂, keep₃, keep₄⟩ := rejectCrossing_run ordered tape cursor
    let out := ordered.writeWord 0 0
    have run : Exec tape lowerArcCrossingRam σ cursor 4 (.normal out cursor) :=
      Exec.seqNormal testOrder (Exec.iteZeroNormal orderFalse reject)
    have costs : lowerArcCrossingRamCost R a b c e = 4 := by simp [lowerArcCrossingRamCost, order]
    have result : lowerCircularArcCrossing R a b c e = none := by simp [lowerCircularArcCrossing, order]
    exact ⟨out, by simpa [costs] using run, by simpa [costs] using compile run,
      by simp [out, result, comparisonWord], by simpa [out, result] using output,
      by simpa [out, ordered, Store.writeRegisterValue] using
        (And.intro mem (And.intro keep₁ (And.intro keep₂ (And.intro keep₃ keep₄))))⟩

public theorem lowerArcCrossingRamCost_le (R a b c e : ℝ) :
    lowerArcCrossingRamCost R a b c e ≤ 31 := by
  unfold lowerArcCrossingRamCost
  split
  · dsimp only
    split
    · split
      · split <;> decide
      · decide
    · decide
  · decide

public theorem lowerArcCrossingRam_size : lowerArcCrossingRam.size = 39 := by
  simp [lowerArcCrossingRam, thenInstructions, testSeparation, crossingScale, crossingOrdinate,
    testOrdinates, rejectCrossing, acceptCrossing, Stmt.size]

#print axioms lowerArcCrossingRam_steps
#print axioms lowerArcCrossingRamCost_le
#print axioms lowerArcCrossingRam_size

end BaselineAudit
