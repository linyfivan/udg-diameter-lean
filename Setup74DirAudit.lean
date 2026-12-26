module

public import Param74ThresholdAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

public theorem wordWidth96_eq (n : ℕ) : wordWidth 96 n = 96 * Nat.clog 2 (n + 2) := by
  unfold wordWidth
  rfl

public theorem seg_eq_two_pow (n : ℕ) : seg n = 2 ^ (88 * Nat.clog 2 (n + 2)) := by
  rw [seg_eq, ← pow_mul, Nat.mul_comm]

public theorem clog74_le_succ (n : ℕ) : Nat.clog 2 (n + 2) ≤ n + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have := Nat.lt_two_pow_self (n := n + 1)
  omega

private theorem eval_add_ofNat {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

private theorem eval_seg_shift {w n : ℕ} (segFit : seg n < 2 ^ w) (cells : 256 ≤ 2 ^ w) :
    evalWordBinary .shiftLeft (.word (BitVec.ofNat w 1))
      (.word (BitVec.ofNat w (88 * Nat.clog 2 (n + 2)))) =
      some (.word (BitVec.ofNat w (seg n))) := by
  have segE := seg_eq_two_pow n
  have fit : 2 ^ (88 * Nat.clog 2 (n + 2)) < 2 ^ w := by rw [← segE]; exact segFit
  have hH : 88 * Nat.clog 2 (n + 2) < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ (88 * Nat.clog 2 (n + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [segE]
  exact eval_shiftLeft_one hH fit (by omega)

private theorem holds_of_eq {w a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (e : m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) : Holds m' a v :=
  e.trans h

local macro "dir_omega" : tactic => `(tactic| first
  | omega
  | ((simp only [dir74Relocated, dir74N, dir74Clog, dir74Seg, dir74Delta, dir74Width, dir74Rho,
      dir74A, dir74Bits, dir74Small, dir74E, cstackBase] at *) <;> omega))

@[expose] public def setup74DirHead (C : ℕ) : Stmt :=
  .seq (copyWordCell 0 dir74N)
  (.seq (addConstCell C dir74N 2)
  (.seq (clogCell dir74Clog C)
  (.seq (storeConstCell 88 C)
  (.seq (mulCells (C + 1) C dir74Clog)
  (.seq (storeConstCell 1 (C + 2))
  (.seq (wordOpCells .shiftLeft dir74Seg (C + 2) (C + 1))
  (.seq (storeConstCell 96 C) (mulCells dir74Width C dir74Clog))))))))

@[expose] public def setup74Bases : ℕ → Stmt
  | 0 => storeConstCell 0 224
  | k + 1 => .seq (setup74Bases k) (wordOpCells .add (225 + k) (224 + k) dir74Seg)

@[expose] public def setup74Bits (C : ℕ) : Stmt :=
  .seq (storeConstCell 5 C)
  (.seq (mulCells (C + 1) C dir74Delta)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (storeConstCell 73 C)
  (.seq (mulCells (C + 2) C dir74N) (mulCells dir74Bits (C + 1) (C + 2))))))

@[expose] public def setup74DirBody (C : ℕ) : Stmt :=
  .seq (setup74DirHead C)
  (.seq (setup74Bases 25)
  (.seq (delta74Program C)
  (.seq (setup74Bits C) (smallFlag74Program C))))

@[expose] public def setup74DirProgram (C : ℕ) : Stmt :=
  .seq (relocateInput cstackBase dir74Relocated) (setup74DirBody C)

@[expose] public def setup74DirSteps (n : ℕ) : ℕ :=
  14 * n + 58 * delta74 n + 4 * Nat.clog 2 (n + 2) + 361

public theorem setup74DirSteps_le (n : ℕ) : setup74DirSteps n ≤ 365 * (n + 1) := by
  have := delta74_le_self n
  have := clog74_le_succ n
  unfold setup74DirSteps
  omega

public structure SetupDir74 {w : ℕ} (m : Mem w) (n : ℕ) : Prop where
  dir : Dir74 m n (delta74 n)
  width : Holds m dir74Width (wordWidth 96 n)
  rho : Holds m dir74Rho (delta74 n ^ 2)
  A : Holds m dir74A (delta74 n ^ 2)
  bits : Holds m dir74Bits ((5 * delta74 n + 1) * (73 * n))
  small : Holds m dir74Small (smallFlag74 n (delta74 n))

@[expose] public def SetupDir74Frame {w : ℕ} (C : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → (i < dir74N ∨ dir74Bits < i) → i ≠ dir74Small →
    (i < 224 ∨ 250 ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

@[expose] public def Setup74DirFullFrame {w : ℕ} (C n : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → (i < dir74Relocated ∨ dir74Bits < i) →
    i ≠ dir74Small → (i < 224 ∨ 250 ≤ i) →
    (i < cstackBase + 2 * n + 1 ∨ cstackBase + 4 * n + 2 ≤ i) →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem setup74DirHead_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (nFit : n + 2 < 2 ^ w) (segFit : seg n < 2 ^ w)
    (nCell : Holds m 0 n) :
    MemSpec (setup74DirHead C) m fun k m' ↦
      Holds m' dir74N n ∧ Holds m' dir74Clog (Nat.clog 2 (n + 2)) ∧ Holds m' dir74Seg (seg n) ∧
      Holds m' dir74Width (96 * Nat.clog 2 (n + 2)) ∧
      (∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74N → i ≠ dir74Clog → i ≠ dir74Seg →
        i ≠ dir74Width → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      k = 4 * Nat.clog 2 (n + 2) + 48 := by
  have width : 1 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold Holds at nCell
  unfold setup74DirHead Holds dir74N dir74Clog dir74Seg dir74Width
  mstep copyWordCell_spec nCell
  mstep addConstCell_spec (by cell_read)
  mstep clogCell_spec width (by omega : 0 < n + 2) nFit (by cell_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep wordOpCells_spec (by cell_read) (by cell_read) (eval_seg_shift segFit cells)
  mstep storeConstCell_spec
  mlast mulCells_spec (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, ?_, by omega⟩
  intro i hi hiC h1 h2 h3 h4
  simp (disch := omega) only [cellUpdate_other]

public theorem setup74Bases_spec {w s : ℕ} {m : Mem w} (cells : 256 ≤ 2 ^ w)
    (sCell : Holds m dir74Seg s) :
    ∀ k, k < 26 → MemSpec (setup74Bases k) m fun c m' ↦
      (∀ i, i ≤ k → Holds m' (224 + i) (i * s)) ∧
      (∀ i, i < 2 ^ w → (i < 224 ∨ 225 + k ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      c = 7 * k + 3 := by
  unfold Holds dir74Seg at sCell
  intro k
  induction k with
  | zero =>
    intro _
    simp only [setup74Bases]
    mlast storeConstCell_spec
    refine ⟨fun i hi ↦ ?_, fun i hi h ↦ ?_, rfl⟩
    · obtain rfl : i = 0 := by omega
      simp only [Nat.add_zero, Nat.zero_mul]
      exact cellUpdate_same _ _ _
    · exact cellUpdate_other _ _ hi (by omega) (by omega)
  | succ k ih =>
    intro hk
    simp only [setup74Bases]
    refine MemSpec.bind (ih (by omega)) ?_
    rintro c₁ m₁ ⟨hb, hf, hc⟩
    have sc : m₁ (BitVec.ofNat w 195) = some (.word (BitVec.ofNat w s)) := by
      rw [hf 195 (by omega) (Or.inl (by omega))]
      exact sCell
    unfold dir74Seg
    mlast wordOpCells_spec (hb k le_rfl) sc eval_add_ofNat
    refine ⟨fun i hi ↦ ?_, fun i hi h ↦ ?_, by omega⟩
    · rcases Nat.lt_or_ge i (k + 1) with lt | ge
      · unfold Holds
        rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
        exact hb i (by omega)
      · obtain rfl : i = k + 1 := by omega
        unfold Holds
        rw [show 224 + (k + 1) = 225 + k by omega, Nat.succ_mul]
        exact cellUpdate_same _ _ _
    · rw [cellUpdate_other _ _ hi (by omega) (by omega)]
      exact hf i hi (by omega)

public theorem setup74Bits_spec {w C n Δ : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (nCell : Holds m dir74N n) (dCell : Holds m dir74Delta Δ) :
    MemSpec (setup74Bits C) m fun k m' ↦
      Holds m' dir74Bits ((5 * Δ + 1) * (73 * n)) ∧
      (∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Bits →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k = 33 := by
  unfold Holds dir74N at nCell
  unfold Holds dir74Delta at dCell
  unfold setup74Bits Holds dir74N dir74Delta dir74Bits
  mstep storeConstCell_spec
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast mulCells_spec (by cell_read) (by cell_read)
  refine ⟨by cell_read, ?_, rfl⟩
  intro i hi hiC h1
  simp (disch := omega) only [cellUpdate_other]

public theorem setup74DirBody_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (nFit : n + 2 < 2 ^ w) (segFit : seg n < 2 ^ w)
    (dFit : (delta74 n + 1) ^ 18 < 2 ^ w) (lFit : 24 * Nat.clog 2 (n + 2) < 2 ^ w)
    (nCell : Holds m 0 n) :
    MemSpec (setup74DirBody C) m fun k m' ↦
      Holds m' dir74N n ∧ Holds m' dir74Clog (Nat.clog 2 (n + 2)) ∧ Holds m' dir74Seg (seg n) ∧
      Holds m' dir74Delta (delta74 n) ∧ Holds m' dir74Width (96 * Nat.clog 2 (n + 2)) ∧
      Holds m' dir74Rho (delta74 n ^ 2) ∧ Holds m' dir74A (delta74 n ^ 2) ∧
      Holds m' dir74Bits ((5 * delta74 n + 1) * (73 * n)) ∧
      Holds m' dir74Small (smallFlag74 n (delta74 n)) ∧
      (∀ i, i ≤ 25 → Holds m' (224 + i) (i * seg n)) ∧ SetupDir74Frame C m m' ∧
      k ≤ 4 * Nat.clog 2 (n + 2) + 58 * delta74 n + 345 := by
  have dLt : delta74 n < 2 ^ w := by
    have : delta74 n < (delta74 n + 1) ^ 18 :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by norm_num) _)
    omega
  unfold setup74DirBody
  refine MemSpec.bind (setup74DirHead_spec ctrl cells nFit segFit nCell) ?_
  rintro k₁ m₁ ⟨h193, h194, h195, h197, F₁, rfl⟩
  refine MemSpec.bind (setup74Bases_spec cells h195 25 (by norm_num)) ?_
  rintro k₂ m₂ ⟨hB, F₂, rfl⟩
  have n₂ : Holds m₂ dir74N n := holds_of_eq h193 (F₂ dir74N (by dir_omega) (by dir_omega))
  refine MemSpec.bind (delta74Program_spec ctrl dFit cells n₂) ?_
  rintro k₃ m₃ ⟨d196, d198, d199, F₃, hk₃⟩
  have n₃ : Holds m₃ dir74N n := holds_of_eq n₂
    (F₃ dir74N (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  refine MemSpec.bind (setup74Bits_spec ctrl cells n₃ d196) ?_
  rintro k₄ m₄ ⟨b200, F₄, rfl⟩
  have F₃' : ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta → i ≠ dir74Rho →
      i ≠ dir74A → i ≠ dir74Bits → m₄ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    fun i hi hC h1 h2 h3 h4 ↦ (F₄ i hi hC h4).trans (F₃ i hi hC h1 h2 h3)
  have l₄ : Holds m₄ dir74Clog (Nat.clog 2 (n + 2)) := holds_of_eq h194
    ((F₃' dir74Clog (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega)).trans (F₂ dir74Clog (by dir_omega) (by dir_omega)))
  have d₄ : Holds m₄ dir74Delta (delta74 n) :=
    holds_of_eq d196 (F₄ dir74Delta (by dir_omega) (by dir_omega) (by dir_omega))
  refine MemSpec.mono (smallFlag74Program_spec (by omega) cells lFit dLt l₄ d₄) ?_
  rintro k₅ m₅ ⟨s209, F₅, rfl⟩

  have G₄ : ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Small →
      m₅ (BitVec.ofNat w i) = m₄ (BitVec.ofNat w i) :=
    fun i hi hC h ↦ F₅ i hi (by omega) h
  have G₃ : ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Bits → i ≠ dir74Small →
      m₅ (BitVec.ofNat w i) = m₃ (BitVec.ofNat w i) :=
    fun i hi hC h1 h2 ↦ (G₄ i hi hC h2).trans (F₄ i hi hC h1)
  have G₂ : ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta → i ≠ dir74Rho →
      i ≠ dir74A → i ≠ dir74Bits → i ≠ dir74Small →
      m₅ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    fun i hi hC h1 h2 h3 h4 h5 ↦ (G₃ i hi hC h4 h5).trans (F₃ i hi hC h1 h2 h3)
  have G₁ : ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta → i ≠ dir74Rho →
      i ≠ dir74A → i ≠ dir74Bits → i ≠ dir74Small → (i < 224 ∨ 250 ≤ i) →
      m₅ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
    fun i hi hC h1 h2 h3 h4 h5 h6 ↦ (G₂ i hi hC h1 h2 h3 h4 h5).trans (F₂ i hi (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s209, ?_, ?_, by omega⟩
  · exact holds_of_eq h193 (G₁ dir74N (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  · exact holds_of_eq h194 (G₁ dir74Clog (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  · exact holds_of_eq h195 (G₁ dir74Seg (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  · exact holds_of_eq d196 (G₃ dir74Delta (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega))
  · exact holds_of_eq h197 (G₁ dir74Width (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  · exact holds_of_eq d198 (G₃ dir74Rho (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega))
  · exact holds_of_eq d199 (G₃ dir74A (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega))
  · exact holds_of_eq b200 (G₄ dir74Bits (by dir_omega) (by dir_omega) (by dir_omega))
  · intro i hi
    exact holds_of_eq (hB i hi) (G₂ (224 + i) (by omega) (by omega) (by dir_omega)
      (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))
  · intro i hi hC h1 h2 h3
    exact (G₁ i hi hC (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) h2 h3).trans
      (F₁ i hi hC (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega))

public theorem relocateInput_memSpec {w n K R0 : ℕ} {point : UDG.Spec.Input n} {m : Mem w}
    (input : InputAt m 0 point) (fits : K + 4 * n + 2 < 2 ^ w) (low : R0 < K) :
    MemSpec (relocateInput K R0) m fun k m' ↦
      InputAt m' (K + 2 * n + 1) point ∧
      m' (BitVec.ofNat w R0) = some (.word (BitVec.ofNat w (K + 2 * n + 1))) ∧
      (∀ a, a < 2 ^ w → a ≠ R0 → (a < K + 2 * n + 1 ∨ K + 4 * n + 2 ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      k = 14 * n + 16 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨k, out, e, h1, h2, h3, h4⟩ :=
    relocateInput_exec (tape := tape) (cursor := cursor) input fits low
  exact ⟨k, out, e, h1, h2, h3, h4⟩

public theorem setup74_word_fits (n : ℕ) :
    256 ≤ 2 ^ wordWidth 96 n ∧ cstackBase + 4 * n + 2 < 2 ^ wordWidth 96 n ∧
    seg n < 2 ^ wordWidth 96 n ∧ 24 * Nat.clog 2 (n + 2) < 2 ^ wordWidth 96 n := by
  have cells := delta74_cells_fit n
  have sq : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have q := quadratic_le_seg n
  have sl := seg_lt n
  refine ⟨cells, by unfold cstackBase; omega, sl, ?_⟩
  have lt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
  have le : 2 ^ Nat.clog 2 (n + 2) ≤ seg n := by
    rw [seg_eq]
    exact Nat.le_self_pow (by norm_num) _
  have := segments_fit n
  omega

public theorem setup74DirBody_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 8 ≤ 192) (nCell : Holds m 0 n) :
    MemSpec (setup74DirBody C) m fun k m' ↦
      SetupDir74 m' n ∧ SetupDir74Frame C m m' ∧
      k ≤ 4 * Nat.clog 2 (n + 2) + 58 * delta74 n + 345 := by
  obtain ⟨cells, fits, segFit, lFit⟩ := setup74_word_fits n
  refine MemSpec.mono (setup74DirBody_spec ctrl cells (by unfold cstackBase at fits; omega)
    segFit (delta74_word_fit n) lFit nCell) ?_
  rintro k m' ⟨h193, h194, h195, h196, h197, h198, h199, h200, h209, hB, F, hk⟩
  refine ⟨⟨⟨h193, h194, h195, h196, fun r ↦ ?_⟩, ?_, h198, h199, h200, h209⟩, F, hk⟩
  · have := r.index_lt
    unfold region74Count at this
    have := hB r.index (by omega)
    unfold dir74Base regionBase segBase
    exact this
  · unfold Holds
    rw [congrArg (BitVec.ofNat (wordWidth 96 n)) (wordWidth96_eq n)]
    exact h197

public theorem setup74Dir_spec {n C : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192) (input : InputAt m 0 point) :
    MemSpec (setup74DirProgram C) m fun k m' ↦
      SetupDir74 m' n ∧ Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧ Setup74DirFullFrame C n m m' ∧
      k ≤ setup74DirSteps n := by
  obtain ⟨cells, fits, -, -⟩ := setup74_word_fits n
  unfold setup74DirProgram
  refine MemSpec.bind (relocateInput_memSpec input fits (by dir_omega)) ?_
  rintro k₁ m₁ ⟨inp, rel, F₁, rfl⟩
  have n0 : Holds m₁ 0 n := by
    unfold Holds
    rw [F₁ 0 (by omega) (by dir_omega) (Or.inl (by dir_omega))]
    exact input.size
  refine MemSpec.mono (setup74DirBody_spec_word ctrl n0) ?_
  rintro k₂ m₂ ⟨S, F₂, hk₂⟩
  unfold cstackBase at fits
  refine ⟨S, ?_, ⟨?_, fun j hj ↦ ?_⟩, ?_, ?_⟩
  · exact holds_of_eq rel (F₂ dir74Relocated (by dir_omega) (by dir_omega) (by dir_omega)
      (by dir_omega) (by dir_omega))
  · rw [F₂ _ (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega)]
    exact inp.size
  · rw [F₂ _ (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega)]
    exact inp.coords j hj
  · intro i hi hC h1 h2 h3 h4
    exact (F₂ i hi hC (by dir_omega) h2 h3).trans (F₁ i hi (by dir_omega) h4)
  · unfold setup74DirSteps
    omega

public theorem setup74Dir_spec_init {n C : ℕ} {point : UDG.Spec.Input n}
    {s : MachineState (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (init : initialState (wordWidth 96 n) point = some s) :
    MemSpec (setup74DirProgram C) s.memory fun k m' ↦
      SetupDir74 m' n ∧ Holds m' dir74Relocated (cstackBase + 2 * n + 1) ∧
      InputAt m' (cstackBase + 2 * n + 1) point ∧ Setup74DirFullFrame C n s.memory m' ∧
      k ≤ setup74DirSteps n :=
  setup74Dir_spec ctrl (initialState_inputAt init)

public theorem SetupDir74.small_zero {w : ℕ} {m : Mem w} (h : SetupDir74 m 0) :
    Holds m dir74Small 1 ∧ Holds m dir74Delta 0 := by
  have hs := h.small
  have hd := h.dir.2.2.2.1
  rw [smallFlag74_zero] at hs
  rw [delta74_zero] at hd
  exact ⟨hs, hd⟩

public theorem SetupDir74.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir74 m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir74 m' n := by
  have rd : ∀ {a v : ℕ}, Holds m a v → 192 ≤ a → a < 256 → Holds m' a v := fun hv la ua ↦
    Holds.of_same hv s (by unfold cstackBase at fits; omega) (by unfold low74Dir; omega)
      (by unfold cstackBase; omega)
  exact ⟨h.dir.of_same s fits, rd h.width (by dir_omega) (by dir_omega),
    rd h.rho (by dir_omega) (by dir_omega), rd h.A (by dir_omega) (by dir_omega),
    rd h.bits (by dir_omega) (by dir_omega), rd h.small (by dir_omega) (by dir_omega)⟩

public theorem Setup74DirFullFrame.same_reserved {w C n : ℕ} {m m' : Mem w}
    (ctrl : C + 8 ≤ 192) (h : Setup74DirFullFrame C n m m') :
    Same dir74E dir74Small m m' ∧ Same (dir74Small + 1) 224 m m' ∧
      Same 250 cstackBase m m' := by
  refine ⟨fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩ <;>
    exact h i fi (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega)

public theorem Setup74DirFullFrame.same_above {w C n : ℕ} {m m' : Mem w}
    (ctrl : C + 8 ≤ 192) (h : Setup74DirFullFrame C n m m') :
    Same (cstackBase + 4 * n + 2) (2 ^ w) m m' :=
  fun i fi li _ ↦ h i fi (by dir_omega) (by dir_omega) (by dir_omega) (by dir_omega)
    (Or.inr li)

public theorem Dir74Static.of_setup {w n : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : SetupDir74 m n) (hΔ : ctx.Δ = delta74 n)
    (E : Holds m dir74E ctx.E) (r0 : Holds m dir74R0 (ctx.E - 4 * ctx.Δ))
    (rounds : Holds m dir74Rounds ctx.activeRounds) (pieces : Holds m dir74Pieces L.count)
    (bdCount : Holds m dir74Bd L.B) (groups : Holds m dir74Groups L.G)
    (large : Holds m dir74Large (L.largeCount ctx.graph ctx.Δ)) : Dir74Static m ctx L := by
  refine ⟨?_, h.width, ?_, ?_, ?_, E, r0, rounds, pieces, bdCount, groups, large, ?_⟩ <;>
    rw [hΔ]
  · exact h.dir
  · exact h.rho
  · exact h.A
  · exact h.bits
  · exact h.small

#print axioms wordWidth96_eq
#print axioms seg_eq_two_pow
#print axioms clog74_le_succ
#print axioms setup74DirSteps_le
#print axioms setup74DirHead_spec
#print axioms setup74Bases_spec
#print axioms setup74Bits_spec
#print axioms setup74DirBody_spec
#print axioms relocateInput_memSpec
#print axioms setup74_word_fits
#print axioms setup74DirBody_spec_word
#print axioms setup74Dir_spec
#print axioms setup74Dir_spec_init
#print axioms SetupDir74.small_zero
#print axioms SetupDir74.of_same
#print axioms Setup74DirFullFrame.same_reserved
#print axioms Setup74DirFullFrame.same_above
#print axioms Dir74Static.of_setup

end BaselineAudit
