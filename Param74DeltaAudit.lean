module

public import Static74Audit
public import Cache74ParamsAudit
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BaselineAudit
open UDG.Ram

@[expose] public def delta74 (n : ℕ) : ℕ := Nat.nthRoot 18 n

public theorem delta74_pow_le (n : ℕ) : delta74 n ^ 18 ≤ n :=
  Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))

public theorem lt_delta74_succ_pow (n : ℕ) : n < (delta74 n + 1) ^ 18 :=
  Nat.lt_pow_nthRoot_add_one (by norm_num) n

public theorem le_delta74_iff {d n : ℕ} : d ≤ delta74 n ↔ d ^ 18 ≤ n :=
  Nat.le_nthRoot_iff (by norm_num)

public theorem delta74_eq_iff {d n : ℕ} : delta74 n = d ↔ d ^ 18 ≤ n ∧ n < (d + 1) ^ 18 := by
  constructor
  · rintro rfl
    exact ⟨delta74_pow_le n, lt_delta74_succ_pow n⟩
  · rintro ⟨h1, h2⟩
    exact Nat.nthRoot_eq_of_le_of_lt h1 h2

public theorem delta74_eq_findGreatest (n : ℕ) :
    delta74 n = Nat.findGreatest (fun d ↦ d ^ 18 ≤ n) n := by
  have le_n : delta74 n ≤ n := (Nat.le_self_pow (by norm_num) _).trans (delta74_pow_le n)
  apply le_antisymm
  · exact Nat.le_findGreatest le_n (delta74_pow_le n)
  · exact le_delta74_iff.mpr (Nat.findGreatest_spec (P := fun d ↦ d ^ 18 ≤ n) (Nat.zero_le n)
      (by simp))

public theorem delta74_zero : delta74 0 = 0 := delta74_eq_iff.mpr ⟨by norm_num, by norm_num⟩

public theorem delta74_mono : Monotone delta74 :=
  fun _ _ h ↦ le_delta74_iff.mpr ((delta74_pow_le _).trans h)

public theorem delta74_le_self (n : ℕ) : delta74 n ≤ n :=
  (Nat.le_self_pow (by norm_num) _).trans (delta74_pow_le n)

public theorem delta74_sq_le (n : ℕ) : delta74 n ^ 2 ≤ n := by
  rcases Nat.eq_zero_or_pos (delta74 n) with h | h
  · rw [h]; simp
  · exact (Nat.pow_le_pow_right h (by norm_num)).trans (delta74_pow_le n)

public theorem delta74_pos_iff {n : ℕ} : 0 < delta74 n ↔ 0 < n := by
  have := (le_delta74_iff (d := 1) (n := n))
  simp only [one_pow] at this
  omega

public theorem delta74_succ_pow_le (n : ℕ) : (delta74 n + 1) ^ 18 ≤ 2 ^ 18 * (n + 1) := by
  rcases Nat.eq_zero_or_pos (delta74 n) with h | h
  · rw [h]; norm_num; omega
  · calc (delta74 n + 1) ^ 18 ≤ (2 * delta74 n) ^ 18 := Nat.pow_le_pow_left (by omega) 18
      _ = 2 ^ 18 * delta74 n ^ 18 := mul_pow _ _ _
      _ ≤ 2 ^ 18 * (n + 1) := Nat.mul_le_mul_left _ ((delta74_pow_le n).trans (by omega))

private theorem le_rpow_iff_pow_le (n d : ℕ) :
    (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 18) ↔ d ^ 18 ≤ n := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num), show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_pow, Nat.cast_le]

public theorem delta74_eq_floor_rpow (n : ℕ) :
    delta74 n = ⌊(n : ℝ) ^ ((1 : ℝ) / 18)⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨(le_rpow_iff_pow_le n _).mpr (delta74_pow_le n), ?_⟩
  by_contra h
  have := (le_rpow_iff_pow_le n (delta74 n + 1)).mp (by push_cast; exact not_lt.mp h)
  have := lt_delta74_succ_pow n
  omega

public theorem delta74_le_rpow (n : ℕ) : (delta74 n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 18) :=
  (le_rpow_iff_pow_le n _).mpr (delta74_pow_le n)

public theorem rpow_lt_delta74_succ (n : ℕ) :
    (n : ℝ) ^ ((1 : ℝ) / 18) < (delta74 n : ℝ) + 1 := by
  rw [delta74_eq_floor_rpow]
  exact Nat.lt_floor_add_one _

public theorem rpow_lt_two_mul_delta74 {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ ((1 : ℝ) / 18) < 2 * (delta74 n : ℝ) := by
  have h1 : (1 : ℝ) ≤ delta74 n := by exact_mod_cast delta74_pos_iff.mpr hn
  have := rpow_lt_delta74_succ n
  linarith

public theorem delta74_word_fit (n : ℕ) : (delta74 n + 1) ^ 18 < 2 ^ wordWidth 96 n := by
  have h1 := delta74_succ_pow_le n
  have h2 := quadratic_le_seg n
  have h3 := segments_fit n
  have h4 : 2 ^ 18 * (n + 1) < 256 * (512 * (n + 2) ^ 2) := by nlinarith
  calc (delta74 n + 1) ^ 18 ≤ 2 ^ 18 * (n + 1) := h1
    _ < 256 * (512 * (n + 2) ^ 2) := h4
    _ ≤ 256 * seg n := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ wordWidth 96 n := h3

public theorem delta74_cells_fit (n : ℕ) : 256 ≤ 2 ^ wordWidth 96 n := by
  have := low_le_seg n
  have := seg_lt n
  omega

local macro "frame_close" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact Keeps.refl _ _ _ _
  | refine Keeps.update ?_ (by omega) (by omega))))

private theorem eval_le_pow18 {w x n : ℕ} (fit : x ^ 18 < 2 ^ w) (nFit : n < 2 ^ w) :
    evalWordBinary .le
      (.word (BitVec.ofNat w (x * x * (x * x) * (x * x * (x * x)) *
        (x * x * (x * x) * (x * x * (x * x))) * (x * x))))
      (.word (BitVec.ofNat w n)) =
      some (.word (BitVec.ofNat w (if x ^ 18 ≤ n then 1 else 0))) := by
  have e : x * x * (x * x) * (x * x * (x * x)) * (x * x * (x * x) * (x * x * (x * x))) *
      (x * x) = x ^ 18 := by ring
  rw [e]
  exact eval_le_ofNat fit nFit

@[expose] public def delta74Test (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 1) C 1)
  (.seq (mulCells (C + 2) (C + 1) (C + 1))
  (.seq (mulCells (C + 3) (C + 2) (C + 2))
  (.seq (mulCells (C + 4) (C + 3) (C + 3))
  (.seq (mulCells (C + 5) (C + 4) (C + 4))
  (.seq (mulCells (C + 6) (C + 5) (C + 2))
    (wordOpCells .le (C + 7) (C + 6) dir74N))))))

@[expose] public def delta74Body (C : ℕ) : Stmt :=
  .seq (addConstCell C C 1) (delta74Test C)

@[expose] public def delta74Program (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 C)
  (.seq (delta74Test C)
  (.seq (whileCell (C + 7) (delta74Body C))
  (.seq (copyWordCell C dir74Delta)
  (.seq (mulCells dir74Rho C C) (copyWordCell dir74Rho dir74A)))))

@[expose] public def Delta74Frame {w : ℕ} (C : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta → i ≠ dir74Rho → i ≠ dir74A →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem delta74Test_spec {w C d n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (fit : (d + 1) ^ 18 < 2 ^ w) (nFit : n < 2 ^ w)
    (dCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)))
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (delta74Test C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (if (d + 1) ^ 18 ≤ n then 1 else 0))) ∧
      Keeps 0 (C + 1) (C + 8) m m' ∧ k = 48 := by
  unfold delta74Test
  unfold dir74N at nCell ⊢
  mstep addConstCell_spec dCell
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast wordOpCells_spec (by cell_read) (by cell_read) (eval_le_pow18 fit nFit)
  refine ⟨by cell_read, ?_, rfl⟩
  frame_close

public theorem delta74Program_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (fit : (delta74 n + 1) ^ 18 < 2 ^ w) (cells : 256 ≤ 2 ^ w)
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (delta74Program C) m fun k m' ↦
      Holds m' dir74Delta (delta74 n) ∧ Holds m' dir74Rho (delta74 n ^ 2) ∧
      Holds m' dir74A (delta74 n ^ 2) ∧ Delta74Frame C m m' ∧ k ≤ 58 * delta74 n + 69 := by
  have nFit : n < 2 ^ w := lt_trans (lt_delta74_succ_pow n) fit
  have iff := fun d : ℕ ↦ le_delta74_iff (d := d) (n := n)
  generalize delta74 n = D at fit iff ⊢
  have nC : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := nCell
  unfold delta74Program Delta74Frame Holds dir74Delta dir74Rho dir74A
  mstep storeConstCell_spec
  refine MemSpec.bind (delta74Test_spec (d := 0) ctrl cells
    (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 18) fit) nFit (by cell_read)
    (by unfold dir74N; cell_read)) ?_
  rintro k₁ m₁ ⟨f₁, K₁, hk₁⟩
  have K₀ : Keeps 0 C (C + 8) m m₁ :=
    (Keeps.cellUpdate m _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
      (K₁.mono le_rfl (by omega) le_rfl)
  have c₀ : m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w 0)) := by
    rw [K₁.read (by omega) (by omega) (by omega)]
    cell_read
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun d m' ↦ d ≤ D ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (if (d + 1) ^ 18 ≤ n then 1 else 0))) ∧
      Keeps 0 C (C + 8) m m')
    (fun d ↦ D - d) (fun d ↦ 58 * (D - d)) (by omega) (fun _ _ h ↦ ⟨_, h.2.2.1⟩) ?_
    (g := 0) ⟨by omega, c₀, f₁, K₀⟩) ?_
  · rintro d m₂ v ⟨hd, hc, hf, hK⟩ hv hz
    have hcond : (d + 1) ^ 18 ≤ n := by
      by_contra h
      rw [hf] at hv
      simp only [h, ↓reduceIte] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    have hd1 : d + 1 ≤ D := (iff _).mpr hcond
    have hn : m₂ (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) := by
      unfold dir74N
      rw [hK.read (by omega) (by omega) (by omega)]
      exact nC
    unfold delta74Body
    mstep addConstCell_spec hc
    refine MemSpec.mono (delta74Test_spec (d := d + 1) ctrl cells
      (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 18) fit) nFit (by cell_read)
      (by unfold dir74N at hn ⊢; cell_read)) ?_
    rintro k₃ m₃ ⟨f₃, K₃, hk₃⟩
    refine ⟨d + 1, ⟨hd1, ?_, f₃, ?_⟩, by omega, ?_⟩
    · rw [K₃.read (by omega) (by omega) (by omega)]
      cell_read
    · exact (hK.trans (Keeps.cellUpdate m₂ _ (by omega) (Or.inr ⟨le_rfl, by omega⟩))).trans
        (K₃.mono le_rfl (by omega) le_rfl)
    · have : 58 * (D - (d + 1)) + 58 = 58 * (D - d) := by omega
      omega
  · rintro k₂ m₂ ⟨g, ⟨hg, hc, hf, hK⟩, hzero, hk₂⟩
    have hnot : ¬ (g + 1) ^ 18 ≤ n := by
      intro h
      have e := Value.word.inj (Option.some.inj (hf.symm.trans hzero))
      simp only [h, ↓reduceIte] at e
      exact ofNat_word_ne_zero one_pos (by omega) e
    have hgD : g = D := by
      have := mt (iff (g + 1)).mp hnot
      omega
    subst hgD
    mstep copyWordCell_spec hc
    mstep mulCells_spec (by cell_read) (by cell_read)
    mlast copyWordCell_spec (by cell_read)
    refine ⟨by cell_read, by rw [sq]; cell_read, by rw [sq]; cell_read, ?_, by omega⟩
    intro i hi hiC h1 h2 h3
    simp (disch := omega) only [cellUpdate_other]
    exact hK.read hi (by omega) (by omega)

public theorem delta74Program_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 8 ≤ 192) (nCell : Holds m dir74N n) :
    MemSpec (delta74Program C) m fun k m' ↦
      Holds m' dir74Delta (delta74 n) ∧ Holds m' dir74Rho (delta74 n ^ 2) ∧
      Holds m' dir74A (delta74 n ^ 2) ∧ Delta74Frame C m m' ∧ k ≤ 58 * delta74 n + 69 :=
  delta74Program_spec ctrl (delta74_word_fit n) (delta74_cells_fit n) nCell

public theorem Delta74Frame.same_low {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (h : Delta74Frame C m m') : Same 0 C m m' :=
  fun i fi _ ui ↦ h i fi (Or.inl ui) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega)

public theorem Delta74Frame.keeps {w C : ℕ} {m m' : Mem w} (h : Delta74Frame C m m') :
    Keeps (C + 8) dir74Delta (dir74A + 1) m m' :=
  fun i fi ci wi ↦ h i fi (Or.inr ci) (by unfold dir74Delta at wi ⊢; unfold dir74A at wi; omega)
    (by unfold dir74Rho; unfold dir74Delta dir74A at wi; omega)
    (by unfold dir74A at wi ⊢; unfold dir74Delta at wi; omega)

public theorem Delta74Frame.same_width {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (h : Delta74Frame C m m') : Same dir74Width (dir74Width + 1) m m' :=
  fun i fi li ui ↦ h i fi (Or.inr (by unfold dir74Width at li; omega))
    (by unfold dir74Width at li; unfold dir74Delta; omega)
    (by unfold dir74Width at ui; unfold dir74Rho; omega)
    (by unfold dir74Width at ui; unfold dir74A; omega)

#print axioms delta74_pow_le
#print axioms lt_delta74_succ_pow
#print axioms le_delta74_iff
#print axioms delta74_eq_iff
#print axioms delta74_eq_findGreatest
#print axioms delta74_zero
#print axioms delta74_mono
#print axioms delta74_le_self
#print axioms delta74_sq_le
#print axioms delta74_pos_iff
#print axioms delta74_succ_pow_le
#print axioms delta74_eq_floor_rpow
#print axioms delta74_le_rpow
#print axioms rpow_lt_delta74_succ
#print axioms rpow_lt_two_mul_delta74
#print axioms delta74_word_fit
#print axioms delta74_cells_fit
#print axioms delta74Test_spec
#print axioms delta74Program_spec
#print axioms delta74Program_spec_word
#print axioms Delta74Frame.same_low
#print axioms Delta74Frame.keeps
#print axioms Delta74Frame.same_width

end BaselineAudit
