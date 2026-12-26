module

public import Setup74DirAudit
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram

local macro "dir_omega_lit" : tactic => `(tactic| first
  | omega
  | ((simp only [dir74Relocated, dir74E, dir74Small, cstackBase, low74Dir]) <;> omega))

public theorem inputCoord_half {n : ℕ} (point : UDG.Spec.Input n) (j : ℕ) :
    inputCoord (fun v ↦ halfCoordinates (point v)) j = inputCoord point j / 2 := by
  unfold inputCoord halfCoordinates
  split_ifs <;> simp

@[expose] public def halveRealDeref (srcPtr dstPtr : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 srcPtr)
  (.seq (.prim (.load .real 0 1))
  (.seq (.prim (.realConst 2 2))
  (.seq (.prim (.realBinary .div 0 0 2))
  (.seq (loadRankArcControl 1 7 dstPtr) (.prim (.store 1 0))))))

public theorem halveRealDeref_exec {w srcPtr dstPtr p q : ℕ} {x : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (srcFits : srcPtr < 2 ^ w) (dstFits : dstPtr < 2 ^ w)
    (src : σ.memory (BitVec.ofNat w srcPtr) = some (.word (BitVec.ofNat w p)))
    (dst : σ.memory (BitVec.ofNat w dstPtr) = some (.word (BitVec.ofNat w q)))
    (cell : σ.memory (BitVec.ofNat w p) = some (.real x)) :
    ∃ out : Store w, Exec tape (halveRealDeref srcPtr dstPtr) σ cursor 8 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory q (.real (x / 2)) := by
  obtain ⟨s1, e1, r1, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := srcPtr) (tape := tape)
    (cursor := cursor) 1 7 srcFits src
  let s2 := s1.writeRegisterValue 0 (.real x)
  have e2 : Exec tape (.prim (.load .real 0 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 1 r1 (by rw [m1]; exact cell)
  let s3 := s2.writeRegisterValue 2 (.real ((2 : ℚ) : ℝ))
  have e3 : Exec tape (.prim (.realConst 2 2)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.realConstant 2 2
  let s4 := s3.writeRegisterValue 0 (.real (x / 2))
  have e4 : Exec tape (.prim (.realBinary .div 0 0 2)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.realBinaryValue .div 0 0 2 (a := x) (b := ((2 : ℚ) : ℝ))
      (by simp [s3, s2, Store.writeRegisterValue]) (by simp [s3])
      (by simp [evalRealBinary])
  obtain ⟨s5, e5, r1', m5, f5⟩ := loadRankArcControl_exec (σ := s4) (slot := dstPtr)
    (tape := tape) (cursor := cursor) 1 7 dstFits (by simpa [s4, s3, s2, m1] using dst)
  have e6 := Exec.storeRealValue (σ := s5) (tape := tape) (cursor := cursor) 1 0
    (pointer := BitVec.ofNat w q) (value := x / 2) r1'
    (by rw [f5 0 (by decide) (by decide)]; simp [s4])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, m5, s4, s3, s2, m1]

public theorem halveRealDeref_spec {w srcPtr dstPtr p q : ℕ} {x : ℝ} {m : Mem w}
    (src : m (BitVec.ofNat w srcPtr) = some (.word (BitVec.ofNat w p)))
    (dst : m (BitVec.ofNat w dstPtr) = some (.word (BitVec.ofNat w q)))
    (cell : m (BitVec.ofNat w p) = some (.real x))
    (srcFits : srcPtr < 2 ^ w := by omega) (dstFits : dstPtr < 2 ^ w := by omega) :
    MemSpec (halveRealDeref srcPtr dstPtr) m (Writes 8 (cellUpdate m q (.real (x / 2)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact halveRealDeref_exec srcFits dstFits src dst cell

@[expose] public def setup74HalveBody (C : ℕ) : Stmt :=
  .seq (halveRealDeref C (C + 1))
  (.seq (addConstCell C C 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell (C + 2) (C + 2) 1)))

@[expose] public def setup74InputProgram (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74Relocated C)
  (.seq (copyWordCell (dir74Base .input) (C + 1))
  (.seq (storeWordDeref dir74N (C + 1) 0)
  (.seq (wordOpCells .add (C + 2) dir74N dir74N)
  (.seq (addConstCell C C 1)
  (.seq (addConstCell (C + 1) (C + 1) 1)
    (whileCell (C + 2) (setup74HalveBody C)))))))

@[expose] public def setup74Program (C C' : ℕ) : Stmt :=
  .seq (setup74DirProgram C) (setup74InputProgram C')

@[expose] public def setup74InputSteps (n : ℕ) : ℕ := 60 * n + 37

@[expose] public def setup74Steps (n : ℕ) : ℕ := setup74DirSteps n + setup74InputSteps n

public theorem setup74InputSteps_le (n : ℕ) : setup74InputSteps n ≤ 60 * (n + 1) := by
  unfold setup74InputSteps
  omega

public theorem setup74Steps_le (n : ℕ) : setup74Steps n ≤ 425 * (n + 1) := by
  have := setup74DirSteps_le n
  unfold setup74Steps setup74InputSteps
  omega

@[expose] public def Setup74InputFrame {w : ℕ} (C n : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) →
    (i < regionBase n .input ∨ regionBase n .input + 2 * n + 1 ≤ i) →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

private theorem eval_add_self {w n : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w n)) (.word (BitVec.ofNat w n)) =
      some (.word (BitVec.ofNat w (2 * n))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul]

private def HalveInv {w n : ℕ} (C X S : ℕ) (point : UDG.Spec.Input n) (m : Mem w)
    (i : ℕ) (m' : Mem w) : Prop :=
  ∃ t, t + i = 2 * n ∧ Holds m' C (X + 1 + t) ∧ Holds m' (C + 1) (S + 1 + t) ∧
    Holds m' (C + 2) i ∧ Holds m' S n ∧
    (∀ j, j < t → m' (BitVec.ofNat w (S + 1 + j)) = some (.real (inputCoord point j / 2))) ∧
    (∀ a, a < 2 ^ w → (a < C ∨ C + 8 ≤ a) → (a < S ∨ S + 2 * n + 1 ≤ a) →
      m' (BitVec.ofNat w a) = m (BitVec.ofNat w a))

public theorem setup74InputProgram_spec {w n C X S : ℕ} {point : UDG.Spec.Input n}
    {m : Mem w} (ctrl : C + 8 ≤ 192) (hX : cstackBase ≤ X) (lay : X + 2 * n + 1 ≤ S)
    (fit : S + 2 * n + 1 < 2 ^ w)
    (rel : Holds m dir74Relocated X) (base : Holds m (dir74Base .input) S)
    (nCell : Holds m dir74N n) (inp : InputAt m X point) :
    MemSpec (setup74InputProgram C) m fun k m' ↦
      InputAt m' S (fun v ↦ halfCoordinates (point v)) ∧
      (∀ a, a < 2 ^ w → (a < C ∨ C + 8 ≤ a) → (a < S ∨ S + 2 * n + 1 ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      k ≤ setup74InputSteps n := by
  unfold cstackBase at hX
  have cellOk : ∀ i (m' : Mem w), HalveInv C X S point m i m' →
      i < 2 ^ w ∧ m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w i)) := by
    rintro i m' ⟨t, ht, -, -, c2, -⟩
    exact ⟨by omega, c2⟩
  have step : ∀ i (m' : Mem w), HalveInv C X S point m (i + 1) m' →
      MemSpec (setup74HalveBody C) m' (fun k m'' ↦ HalveInv C X S point m i m'' ∧ k ≤ 26) := by
    rintro i m' ⟨t, ht, c0, c1, c2, cS, done, fr⟩
    unfold Holds at c0 c1 c2 cS
    have src : m' (BitVec.ofNat w (X + 1 + t)) = some (.real (inputCoord point t)) := by
      rw [fr _ (by omega) (by omega) (by omega)]
      exact inp.coords t (by omega)
    unfold setup74HalveBody
    mstep halveRealDeref_spec c0 c1 src
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, fun a ha h1 h2 ↦ ?_⟩, by omega⟩
    · unfold Holds
      rw [show X + 1 + (t + 1) = X + 1 + t + 1 by omega]
      cell_read
    · unfold Holds
      rw [show S + 1 + (t + 1) = S + 1 + t + 1 by omega]
      cell_read
    · unfold Holds
      cell_read [Nat.add_sub_cancel]
    · unfold Holds
      cell_read
    · rcases Nat.lt_or_ge j t with lt | ge
      · simp (disch := omega) only [cellUpdate_other]
        exact done j lt
      · obtain rfl : j = t := by omega
        cell_read
    · simp (disch := omega) only [cellUpdate_other]
      exact fr a ha h1 h2
  have e225 : dir74Base .input = 225 := rfl
  unfold setup74InputProgram
  rw [e225] at base ⊢
  unfold Holds dir74Relocated at rel
  unfold Holds at base
  unfold Holds dir74N at nCell
  unfold dir74Relocated dir74N
  mstep copyWordCell_spec rel
  mstep copyWordCell_spec (by cell_read)
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (by cell_read) (by cell_read) eval_add_self
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 26) (HalveInv C X S point m)
    (by omega) cellOk step (N := 2 * n) ⟨0, by omega, by unfold Holds; cell_read,
      by unfold Holds; cell_read, by unfold Holds; cell_read, by unfold Holds; cell_read,
      fun j hj ↦ absurd hj (by omega),
      fun a ha h1 h2 ↦ by simp (disch := omega) only [Nat.add_zero, cellUpdate_other]⟩) ?_
  rintro k m' ⟨⟨t, ht, -, -, -, cS, done, fr⟩, hk⟩
  refine ⟨⟨cS, fun j hj ↦ ?_⟩, fr, ?_⟩
  · rw [inputCoord_half]
    exact done j (by omega)
  · unfold setup74InputSteps
    omega

public theorem setup74Input_layout (n : ℕ) :
    cstackBase + 2 * n + 1 + 2 * n + 1 ≤ regionBase n .input ∧
    regionBase n .input + 2 * n + 1 < 2 ^ wordWidth 96 n ∧
    regionBase n .input = seg n := by
  have q := quadratic_le_seg n
  have sq : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have e : regionBase n .input = seg n := by
    simp only [regionBase, segBase, Region74.index, one_mul]
  refine ⟨?_, ?_, e⟩
  · rw [e]; unfold cstackBase; omega
  · exact regionBase_add_lt (n := n) (a := 2 * n + 1) .input (by omega)

public theorem setup74Input_spec {n C : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192) (dir : SetupDir74 m n)
    (rel : Holds m dir74Relocated (cstackBase + 2 * n + 1))
    (inp : InputAt m (cstackBase + 2 * n + 1) point) :
    MemSpec (setup74InputProgram C) m fun k m' ↦
      SetupDir74 m' n ∧
      InputAt m' (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      Setup74InputFrame C n m m' ∧ k ≤ setup74InputSteps n := by
  obtain ⟨lay, fit, -⟩ := setup74Input_layout n
  obtain ⟨cells, -, -, -⟩ := setup74_word_fits n
  refine MemSpec.mono (setup74InputProgram_spec ctrl (by unfold cstackBase; omega) lay fit rel
    (dir.dir.2.2.2.2 .input) dir.dir.1 inp) ?_
  rintro k m' ⟨half, F, hk⟩
  refine ⟨dir.of_same (fun i fi li ui ↦ ?_) (by unfold cstackBase; omega), half, F, hk⟩
  unfold low74Dir at li
  unfold cstackBase at ui lay
  exact F i fi (by omega) (Or.inl (by omega))

public theorem Setup74InputFrame.same {w C n : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (h : Setup74InputFrame C n m m') :
    Same low74Dir (regionBase n .input) m m' ∧
      Same (regionBase n .input + 2 * n + 1) (2 ^ w) m m' := by
  refine ⟨fun i fi li ui ↦ h i fi (by unfold low74Dir at li; omega) (Or.inl ui),
    fun i fi li _ ↦ h i fi (by have := (setup74Input_layout n).1; unfold cstackBase at this; omega)
      (Or.inr li)⟩

public theorem InputAt.ofInput {w n b : ℕ} {m : Mem w} {point : UDG.Spec.Input n} {E Δ : ℕ}
    (h : InputAt m b (fun v ↦ halfCoordinates (point v))) :
    InputAt m b (Section74Context.ofInput point E Δ).point :=
  h

public theorem setup74_spec {n C C' : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192) (ctrl' : C' + 8 ≤ 192)
    (input : InputAt m 0 point) :
    MemSpec (setup74Program C C') m fun k m' ↦
      SetupDir74 m' n ∧
      InputAt m' (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧
      Same dir74E dir74Small m m' ∧ Same (dir74Small + 1) 224 m m' ∧ Same 250 cstackBase m m' ∧
      Same (regionBase n .input + 2 * n + 1) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ setup74Steps n := by
  obtain ⟨lay, fit, -⟩ := setup74Input_layout n
  unfold setup74Program
  refine MemSpec.bind (setup74Dir_spec ctrl input) ?_
  rintro k₁ m₁ ⟨S, rel, inp, F₁, hk₁⟩
  refine MemSpec.mono (setup74Input_spec ctrl' S rel inp) ?_
  rintro k₂ m₂ ⟨S₂, half, F₂, hk₂⟩
  obtain ⟨sameDir, sameAbove⟩ := F₂.same ctrl'
  obtain ⟨r1, r2, r3⟩ := F₁.same_reserved ctrl
  have above₁ := F₁.same_above ctrl
  unfold cstackBase at lay
  have keep : ∀ lo hi, Same lo hi m m₁ → 192 ≤ lo → hi ≤ 256 → Same lo hi m m₂ :=
    fun lo hi s l u ↦ s.trans (sameDir.mono (by unfold low74Dir; omega)
      (by omega))
  refine ⟨S₂, half, ?_, ⟨?_, fun j hj ↦ ?_⟩, keep _ _ r1 (by dir_omega_lit) (by dir_omega_lit),
    keep _ _ r2 (by dir_omega_lit) (by dir_omega_lit), keep _ _ r3 (by decide) (by unfold cstackBase; omega),
    ?_, ?_⟩
  · exact Holds.of_same rel sameDir (by dir_omega_lit) (by dir_omega_lit) (by dir_omega_lit)
  · exact (sameDir.read (by dir_omega_lit) (by dir_omega_lit) (by dir_omega_lit)).trans inp.size
  · exact (sameDir.read (by dir_omega_lit) (by dir_omega_lit) (by dir_omega_lit)).trans
      (inp.coords j hj)
  · exact (above₁.mono (by dir_omega_lit) le_rfl).trans sameAbove
  · unfold setup74Steps
    omega

public theorem setup74_spec_init {n C C' : ℕ} {point : UDG.Spec.Input n}
    {s : MachineState (wordWidth 96 n)} (ctrl : C + 8 ≤ 192) (ctrl' : C' + 8 ≤ 192)
    (init : initialState (wordWidth 96 n) point = some s) :
    MemSpec (setup74Program C C') s.memory fun k m' ↦
      SetupDir74 m' n ∧
      InputAt m' (regionBase n .input) (fun v ↦ halfCoordinates (point v)) ∧
      Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧
      Same dir74E dir74Small s.memory m' ∧ Same (dir74Small + 1) 224 s.memory m' ∧
      Same 250 cstackBase s.memory m' ∧
      Same (regionBase n .input + 2 * n + 1) (2 ^ wordWidth 96 n) s.memory m' ∧
      k ≤ setup74Steps n :=
  setup74_spec ctrl ctrl' (initialState_inputAt init)

#print axioms inputCoord_half
#print axioms halveRealDeref_exec
#print axioms halveRealDeref_spec
#print axioms setup74InputSteps_le
#print axioms setup74Steps_le
#print axioms setup74InputProgram_spec
#print axioms setup74Input_layout
#print axioms setup74Input_spec
#print axioms Setup74InputFrame.same
#print axioms InputAt.ofInput
#print axioms setup74_spec
#print axioms setup74_spec_init

end BaselineAudit
