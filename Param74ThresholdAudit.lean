module

public import Param74DeltaAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def threshold74N0 : ℕ := 2 ^ 234

private theorem threshold74_pow_bound {q : ℕ} (hq : 13 ≤ q) : 24 * (18 * q + 19) < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have big : 8192 ≤ 2 ^ q :=
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    rw [pow_succ]
    omega

public theorem threshold74 {n : ℕ} (hn : threshold74N0 ≤ n) :
    24 * Nat.clog 2 (n + 2) < delta74 n := by
  unfold threshold74N0 at hn
  have n0 : n ≠ 0 := by
    have : 0 < 2 ^ 234 := by positivity
    omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 n := ⟨_, rfl⟩
  have hlo : 2 ^ j ≤ n := hj ▸ Nat.pow_log_le_self 2 n0
  have hhi : n < 2 ^ (j + 1) := hj ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  have j234 : 234 ≤ j := hj ▸ Nat.le_log_of_pow_le (by norm_num) hn
  have hclog : Nat.clog 2 (n + 2) ≤ j + 2 := by
    apply Nat.clog_le_of_le_pow
    have one : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (j + 1)]
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = j / 18 := ⟨_, rfl⟩
  have q13 : 13 ≤ q := by omega
  have hd : 2 ^ q ≤ delta74 n := by
    apply le_delta74_iff.mpr
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlo
  have := threshold74_pow_bound q13
  omega

public theorem exists_threshold74 :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → 24 * Nat.clog 2 (n + 2) < delta74 n :=
  ⟨threshold74N0, fun _ hn ↦ threshold74 hn⟩

public theorem smallFlag74_eq_zero_iff {n Δ : ℕ} :
    smallFlag74 n Δ = 0 ↔ 24 * Nat.clog 2 (n + 2) < Δ := by
  unfold smallFlag74
  split_ifs with h <;> simp [h]

public theorem smallFlag74_le_one (n Δ : ℕ) : smallFlag74 n Δ ≤ 1 := by
  unfold smallFlag74
  split_ifs <;> omega

public theorem smallFlag74_eq_le (n Δ : ℕ) :
    smallFlag74 n Δ = if Δ ≤ 24 * Nat.clog 2 (n + 2) then 1 else 0 := by
  unfold smallFlag74
  split_ifs <;> omega

public theorem smallFlag74_of_threshold {n : ℕ} (hn : threshold74N0 ≤ n) :
    smallFlag74 n (delta74 n) = 0 :=
  smallFlag74_eq_zero_iff.mpr (threshold74 hn)

public theorem smallFlag74_delta_zero (n : ℕ) : smallFlag74 n 0 = 1 := by
  unfold smallFlag74
  simp

public theorem smallFlag74_zero : smallFlag74 0 (delta74 0) = 1 := by
  rw [delta74_zero]
  exact smallFlag74_delta_zero 0

section mainPath
variable {n : ℕ} (h : smallFlag74 n (delta74 n) = 0)
include h

public theorem MainPath74.clog_lt : 24 * Nat.clog 2 (n + 2) < delta74 n :=
  smallFlag74_eq_zero_iff.mp h

public theorem MainPath74.delta_ge : 25 ≤ delta74 n := by
  have := MainPath74.clog_lt h
  have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

public theorem MainPath74.n_ge_pow : 25 ^ 18 ≤ n :=
  le_delta74_iff.mp (MainPath74.delta_ge h)

public theorem MainPath74.two_le : 2 ≤ n := by
  have := MainPath74.n_ge_pow h
  have : (2 : ℕ) ≤ 25 ^ 18 := by norm_num
  omega

omit h in

public theorem MainPath74.rho_le : delta74 n ^ 2 ≤ n := delta74_sq_le n

public theorem MainPath74.four_delta_succ_le : 4 * delta74 n + 1 ≤ n := by
  have d25 := MainPath74.delta_ge h
  have sq := delta74_sq_le n
  have : 25 * delta74 n ≤ delta74 n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ d25
  omega

end mainPath

public theorem bits74_le_seg (n : ℕ) : (5 * delta74 n + 1) * (73 * n) ≤ seg n := by
  have d := delta74_le_self n
  have q := quadratic_le_seg n
  have : (5 * delta74 n + 1) * (73 * n) ≤ (5 * n + 1) * (73 * n) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

@[expose] public def smallFlag74Program (C : ℕ) : Stmt :=
  .seq (storeConstCell 24 C)
  (.seq (mulCells (C + 1) C dir74Clog)
    (wordOpCells .le dir74Small dir74Delta (C + 1)))

@[expose] public def SmallFlag74Frame {w : ℕ} (C : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 2 ≤ i) → i ≠ dir74Small →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem smallFlag74Program_spec {w C n Δ : ℕ} {m : Mem w} (ctrl : C + 2 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (fit : 24 * Nat.clog 2 (n + 2) < 2 ^ w) (dFit : Δ < 2 ^ w)
    (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2))) (dCell : Holds m dir74Delta Δ) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small (smallFlag74 n Δ) ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  unfold smallFlag74Program SmallFlag74Frame Holds dir74Small
  unfold Holds dir74Clog at lCell
  unfold Holds dir74Delta at dCell
  unfold dir74Clog dir74Delta
  mstep storeConstCell_spec
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast wordOpCells_spec (by cell_read) (by cell_read) (eval_le_ofNat dFit fit)
  refine ⟨by rw [smallFlag74_eq_le]; cell_read, ?_, rfl⟩
  intro i hi hiC h1
  simp (disch := omega) only [cellUpdate_other]

public theorem smallFlag74Program_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2)))
    (dCell : Holds m dir74Delta (delta74 n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small (smallFlag74 n (delta74 n)) ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  have cells := delta74_cells_fit n
  have fit : 24 * Nat.clog 2 (n + 2) < 2 ^ wordWidth 96 n := by
    have lt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
    have le : 2 ^ Nat.clog 2 (n + 2) ≤ seg n := by
      rw [seg_eq]
      exact Nat.le_self_pow (by norm_num) _
    have := segments_fit n
    omega
  have dFit : delta74 n < 2 ^ wordWidth 96 n := by
    have := delta74_le_self n
    have := low_le_seg n
    have := seg_lt n
    omega
  exact smallFlag74Program_spec ctrl cells fit dFit lCell dCell

public theorem smallFlag74Program_spec_main {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (hn : threshold74N0 ≤ n)
    (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2))) (dCell : Holds m dir74Delta (delta74 n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 0 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (smallFlag74Program_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨smallFlag74_of_threshold hn ▸ h, f, hk⟩

public theorem smallFlag74Program_spec_zero {C : ℕ} {m : Mem (wordWidth 96 0)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (0 + 2)))
    (dCell : Holds m dir74Delta (delta74 0)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 1 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (smallFlag74Program_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨smallFlag74_zero ▸ h, f, hk⟩

public theorem SmallFlag74Frame.same_low {w C : ℕ} {m m' : Mem w} (ctrl : C + 2 ≤ 192)
    (h : SmallFlag74Frame C m m') : Same 0 C m m' :=
  fun i fi _ ui ↦ h i fi (Or.inl ui) (by unfold dir74Small; omega)

public theorem SmallFlag74Frame.keeps {w C : ℕ} {m m' : Mem w} (h : SmallFlag74Frame C m m') :
    Keeps (C + 2) dir74Small (dir74Small + 1) m m' :=
  fun i fi ci wi ↦ h i fi (Or.inr ci) (by unfold dir74Small at wi ⊢; omega)

#print axioms threshold74
#print axioms exists_threshold74
#print axioms smallFlag74_eq_zero_iff
#print axioms smallFlag74_le_one
#print axioms smallFlag74_eq_le
#print axioms smallFlag74_of_threshold
#print axioms smallFlag74_delta_zero
#print axioms smallFlag74_zero
#print axioms MainPath74.clog_lt
#print axioms MainPath74.delta_ge
#print axioms MainPath74.n_ge_pow
#print axioms MainPath74.two_le
#print axioms MainPath74.rho_le
#print axioms MainPath74.four_delta_succ_le
#print axioms bits74_le_seg
#print axioms smallFlag74Program_spec
#print axioms smallFlag74Program_spec_word
#print axioms smallFlag74Program_spec_main
#print axioms smallFlag74Program_spec_zero
#print axioms SmallFlag74Frame.same_low
#print axioms SmallFlag74Frame.keeps

end BaselineAudit
