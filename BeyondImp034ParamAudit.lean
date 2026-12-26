module

public import Imp13SetupAudit
public import Imp12Param31ThresholdAudit

namespace BeyondImp034Param

open BaselineAudit ImproveAudit UDG.Ram

section Params

public theorem p34_exists (n : ℕ) : ∃ d : ℕ, n ≤ d ^ 14 :=
  ⟨n, Nat.le_self_pow (by norm_num) n⟩

@[expose] public def p34Delta (n : ℕ) : ℕ := Nat.find (p34_exists n)

@[expose] public def p34Rho (n : ℕ) : ℕ := min n (p34Delta n ^ 2)

@[expose] public def p34A (n : ℕ) : ℕ := p34Rho n

public theorem p34Delta_le_iff {n d : ℕ} : p34Delta n ≤ d ↔ n ≤ d ^ 14 := by
  unfold p34Delta
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    exact h.trans (Nat.pow_le_pow_left hm 14)
  · intro h
    exact ⟨d, le_rfl, h⟩

public theorem le_p34Delta_pow (n : ℕ) : n ≤ p34Delta n ^ 14 := p34Delta_le_iff.mp le_rfl

public theorem lt_p34Delta_iff {n d : ℕ} : d < p34Delta n ↔ d ^ 14 < n := by
  rw [← not_le, p34Delta_le_iff, not_le]

public theorem p34Delta_eq_iff {n d : ℕ} :
    p34Delta n = d ↔ n ≤ d ^ 14 ∧ ∀ e, e < d → e ^ 14 < n := by
  constructor
  · rintro rfl
    exact ⟨le_p34Delta_pow n, fun e he ↦ lt_p34Delta_iff.mp he⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm (p34Delta_le_iff.mpr h1)
    by_contra hc
    exact absurd (h2 _ (not_le.mp hc)) (not_lt.mpr (le_p34Delta_pow n))

public theorem p34Delta_zero : p34Delta 0 = 0 :=
  Nat.le_zero.mp (p34Delta_le_iff.mpr (Nat.zero_le _))

public theorem p34Delta_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p34Delta n :=
  lt_p34Delta_iff.mpr (by simp; omega)

public theorem p34Delta_pred_pow_lt {n : ℕ} (hn : 1 ≤ n) : (p34Delta n - 1) ^ 14 < n :=
  lt_p34Delta_iff.mp (by have := p34Delta_pos hn; omega)

public theorem p34Delta_le_self (n : ℕ) : p34Delta n ≤ n :=
  p34Delta_le_iff.mpr (Nat.le_self_pow (by norm_num) n)

public theorem p34Delta_mono : Monotone p34Delta :=
  fun _ _ h ↦ p34Delta_le_iff.mpr (h.trans (le_p34Delta_pow _))

public theorem p34Delta_eq_nthRoot {n : ℕ} (hn : 1 ≤ n) :
    p34Delta n = Nat.nthRoot 14 (n - 1) + 1 := by
  rw [p34Delta_eq_iff]
  refine ⟨?_, fun e he ↦ ?_⟩
  · have := Nat.lt_pow_nthRoot_add_one (by norm_num : 14 ≠ 0) (n - 1)
    omega
  · have h1 : e ≤ Nat.nthRoot 14 (n - 1) := by omega
    have h2 : Nat.nthRoot 14 (n - 1) ^ 14 ≤ n - 1 :=
      Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
    have h3 := Nat.pow_le_pow_left h1 14
    omega

public theorem p34Delta_pow_le (n : ℕ) : p34Delta n ^ 14 ≤ 2 ^ 14 * n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p34Delta_zero]; norm_num
  · have hpos := p34Delta_pos hn
    rcases Nat.lt_or_ge (p34Delta n) 2 with h1 | h2
    · have : p34Delta n = 1 := by omega
      rw [this]; norm_num; omega
    · calc p34Delta n ^ 14 ≤ (2 * (p34Delta n - 1)) ^ 14 := Nat.pow_le_pow_left (by omega) 14
        _ = 2 ^ 14 * (p34Delta n - 1) ^ 14 := mul_pow _ _ _
        _ ≤ 2 ^ 14 * n := Nat.mul_le_mul_left _ (p34Delta_pred_pow_lt hn).le

public theorem p34Rho_le_self (n : ℕ) : p34Rho n ≤ n := min_le_left _ _

public theorem p34Rho_le_sq (n : ℕ) : p34Rho n ≤ p34Delta n ^ 2 := min_le_right _ _

public theorem p34Rho_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p34Rho n := by
  unfold p34Rho
  have := p34Delta_pos hn
  have : 1 ≤ p34Delta n ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

public theorem p31Delta_le_p34Delta (n : ℕ) : p31Delta n ≤ p34Delta n := by
  rw [p31Delta_le_iff]
  rcases Nat.eq_zero_or_pos (p34Delta n) with h0 | hp
  · have := le_p34Delta_pow n
    rw [h0, zero_pow (by norm_num)] at this
    omega
  · exact (le_p34Delta_pow n).trans (Nat.pow_le_pow_right hp (by norm_num))

public theorem p31Rho_le_p34Rho (n : ℕ) : p31Rho n ≤ p34Rho n := by
  unfold p31Rho p34Rho
  exact min_le_min le_rfl (Nat.pow_le_pow_left (p31Delta_le_p34Delta n) 2)

public theorem p34_Y_pow (n : ℕ) : (((n : ℝ) ^ ((1 : ℝ) / 14)) ^ 14) = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

public theorem p34_Y_nonneg (n : ℕ) : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 14) := by positivity

public theorem p34_one_le_Y {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 14) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

public theorem p34_Y_le_iff (n d : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 14) ≤ d ↔ n ≤ d ^ 14 := by
  rw [← pow_le_pow_iff_left₀ (p34_Y_nonneg n) (Nat.cast_nonneg d) (by norm_num : (14 : ℕ) ≠ 0),
    p34_Y_pow]
  exact_mod_cast Iff.rfl

public theorem p34Delta_ge_Y (n : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 14) ≤ p34Delta n :=
  (p34_Y_le_iff n _).mpr (le_p34Delta_pow n)

public theorem p34Delta_eq_ceil (n : ℕ) : p34Delta n = ⌈(n : ℝ) ^ ((1 : ℝ) / 14)⌉₊ :=
  le_antisymm (p34Delta_le_iff.mpr ((p34_Y_le_iff n _).mp (Nat.le_ceil _)))
    (Nat.ceil_le.mpr (p34Delta_ge_Y n))

public theorem p34Delta_lt_Y_add_one (n : ℕ) :
    (p34Delta n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 14) + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p34Delta_zero]; norm_num
  · have hpos := p34Delta_pos hn
    have h := p34Delta_pred_pow_lt hn
    have hlt : ((p34Delta n - 1 : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 14) := by
      by_contra hc
      exact absurd ((p34_Y_le_iff n _).mp (not_lt.mp hc)) (not_le.mpr h)
    rw [Nat.cast_sub hpos] at hlt
    push_cast at hlt
    linarith

public theorem p34Delta_le_two_Y {n : ℕ} (hn : 1 ≤ n) :
    (p34Delta n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 14) := by
  have := p34Delta_lt_Y_add_one n
  have := p34_one_le_Y hn
  linarith

public theorem p34Rho_ge_Ysq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((1 : ℝ) / 14)) ^ 2 ≤ p34Rho n := by
  set Y := (n : ℝ) ^ ((1 : ℝ) / 14) with hY
  have hY1 : 1 ≤ Y := p34_one_le_Y hn
  have h14 : Y ^ 14 = n := p34_Y_pow n
  unfold p34Rho
  rw [Nat.cast_min, le_min_iff]
  constructor
  · rw [← h14]
    exact pow_le_pow_right₀ hY1 (by norm_num)
  · push_cast
    exact pow_le_pow_left₀ (by linarith) (p34Delta_ge_Y n) 2

public theorem p34Rho_le_four_Ysq {n : ℕ} (hn : 1 ≤ n) :
    (p34Rho n : ℝ) ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 14)) ^ 2 := by
  have h1 : (p34Rho n : ℝ) ≤ (p34Delta n : ℝ) ^ 2 := by exact_mod_cast p34Rho_le_sq n
  have h2 := p34Delta_le_two_Y hn
  have h3 := p34Delta_ge_Y n
  have h0 := p34_Y_nonneg n
  calc (p34Rho n : ℝ) ≤ (p34Delta n : ℝ) ^ 2 := h1
    _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 14)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 14)) ^ 2 := by ring

public theorem p34_Y_pow27 (n : ℕ) :
    ((n : ℝ) ^ ((1 : ℝ) / 14)) ^ 27 = (n : ℝ) ^ ((27 : ℝ) / 14) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

end Params

section Machine

local macro "p34_frame_close" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact Keeps.refl _ _ _ _
  | refine Keeps.update ?_ (by omega) (by omega))))

private theorem p34_eval_lt_pow14 {w x n : ℕ} (fit : x ^ 14 < 2 ^ w) (nFit : n < 2 ^ w) :
    evalWordBinary .lt
      (.word (BitVec.ofNat w (x * x * x * (x * x * x) * (x * x * x * (x * x * x)) *
        (x * x))))
      (.word (BitVec.ofNat w n)) =
      some (.word (BitVec.ofNat w (if x ^ 14 < n then 1 else 0))) := by
  have e : x * x * x * (x * x * x) * (x * x * x * (x * x * x)) * (x * x) = x ^ 14 := by
    ring
  rw [e]
  exact eval_lt_ofNat fit nFit

@[expose] public def p34DeltaTest (C : ℕ) : Stmt :=
  .seq (mulCells (C + 1) C C)
  (.seq (mulCells (C + 2) (C + 1) C)
  (.seq (mulCells (C + 3) (C + 2) (C + 2))
  (.seq (mulCells (C + 4) (C + 3) (C + 3))
  (.seq (mulCells (C + 4) (C + 4) (C + 1))
    (wordOpCells .lt (C + 5) (C + 4) dir74N)))))

@[expose] public def p34DeltaBody (C : ℕ) : Stmt :=
  .seq (addConstCell C C 1) (p34DeltaTest C)

@[expose] public def p34DeltaProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 C)
  (.seq (p34DeltaTest C)
  (.seq (whileCell (C + 5) (p34DeltaBody C))
  (.seq (copyWordCell C dir74Delta)
  (.seq (mulCells (C + 6) C C)
  (.seq (wordOpCells .lt (C + 7) dir74N (C + 6))
  (.seq (iteCell (C + 7) (copyWordCell (C + 6) dir74Rho) (copyWordCell dir74N dir74Rho))
    (copyWordCell dir74Rho dir74A)))))))

public theorem p34Delta_word_fit (n : ℕ) : p34Delta n ^ 14 < 2 ^ wordWidth 96 n := by
  have h1 := p34Delta_pow_le n
  have h2 := quadratic_le_seg n
  have h3 := segments_fit n
  have h4 : 2 ^ 14 * n < 256 * (512 * (n + 2) ^ 2) := by nlinarith
  calc p34Delta n ^ 14 ≤ 2 ^ 14 * n := h1
    _ < 256 * (512 * (n + 2) ^ 2) := h4
    _ ≤ 256 * seg n := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ wordWidth 96 n := h3

public theorem p34DeltaTest_spec {w C d n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (fit : d ^ 14 < 2 ^ w) (nFit : n < 2 ^ w)
    (dCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)))
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p34DeltaTest C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 14 < n then 1 else 0))) ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      Keeps 0 (C + 1) (C + 8) m m' ∧ k = 42 := by
  unfold p34DeltaTest
  unfold dir74N at nCell ⊢
  mstep mulCells_spec dCell dCell
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast wordOpCells_spec (by cell_read) (by cell_read) (p34_eval_lt_pow14 fit nFit)
  refine ⟨by cell_read, by cell_read, ?_, rfl⟩
  p34_frame_close

private theorem p34_rhoSelect_spec {w C n s : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w)
    (sCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w s)))
    (nCell : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)))
    (fCell : m (BitVec.ofNat w (C + 7)) =
      some (.word (BitVec.ofNat w (if n < s then 1 else 0)))) :
    MemSpec (iteCell (C + 7) (copyWordCell (C + 6) 198) (copyWordCell 193 198)) m
      (fun k m' ↦ m' = cellUpdate m 198 (.word (BitVec.ofNat w (if n < s then n else s))) ∧
        k ≤ 8) := by
  by_cases h : n < s
  · simp only [h, ↓reduceIte] at fCell
    refine MemSpec.iteCell_nonzero fCell (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec nCell) ?_
    rintro k m' ⟨rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  · simp only [h, ↓reduceIte] at fCell
    refine MemSpec.iteCell_zero fCell ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec sCell) ?_
    rintro k m' ⟨rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ⟨trivial, by omega⟩

public theorem p34DeltaProgram_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (fit : p34Delta n ^ 14 < 2 ^ w) (cells : 256 ≤ 2 ^ w)
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p34DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p34Delta n) ∧ Holds m' dir74Rho (p34Rho n) ∧
      Holds m' dir74A (p34A n) ∧ Delta74Frame C m m' ∧ k ≤ 52 * p34Delta n + 78 := by
  have nFit : n < 2 ^ w := lt_of_le_of_lt (le_p34Delta_pow n) fit
  have hρ : p34Rho n =
      if n < p34Delta n * p34Delta n then n else p34Delta n * p34Delta n := by
    unfold p34Rho
    split_ifs with h
    · rw [sq]; exact min_eq_left h.le
    · rw [sq]; exact min_eq_right (not_lt.mp h)
  have sqFit : p34Delta n * p34Delta n < 2 ^ w := by
    rcases Nat.eq_zero_or_pos (p34Delta n) with h0 | hp
    · rw [h0]; omega
    · calc p34Delta n * p34Delta n = p34Delta n ^ 2 := (sq _).symm
        _ ≤ p34Delta n ^ 14 := Nat.pow_le_pow_right hp (by norm_num)
        _ < 2 ^ w := fit
  have iffLt := fun d : ℕ ↦ lt_p34Delta_iff (d := d) (n := n)
  have iffLe := fun d : ℕ ↦ p34Delta_le_iff (d := d) (n := n)
  unfold p34A
  rw [hρ]
  clear hρ
  generalize p34Delta n = D at fit iffLt iffLe sqFit ⊢
  have nC : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := nCell
  unfold p34DeltaProgram Delta74Frame Holds dir74Delta dir74Rho dir74A
  mstep storeConstCell_spec
  refine MemSpec.bind (p34DeltaTest_spec (d := 0) ctrl cells
    (by rw [zero_pow (by norm_num)]; omega) nFit (by cell_read)
    (by unfold dir74N; cell_read)) ?_
  rintro k₁ m₁ ⟨f₁, c₁, K₁, hk₁⟩
  have K₀ : Keeps 0 C (C + 8) m m₁ :=
    (Keeps.cellUpdate m _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
      (K₁.mono le_rfl (by omega) le_rfl)
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun d m' ↦ d ≤ D ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 14 < n then 1 else 0))) ∧
      Keeps 0 C (C + 8) m m')
    (fun d ↦ D - d) (fun d ↦ 52 * (D - d)) (by omega) (fun _ _ h ↦ ⟨_, h.2.2.1⟩) ?_
    (g := 0) ⟨by omega, c₁, f₁, K₀⟩) ?_
  · rintro d m₂ v ⟨hd, hc, hf, hK⟩ hv hz
    have hcond : d ^ 14 < n := by
      by_contra h
      rw [hf] at hv
      simp only [h, ↓reduceIte] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    have hd1 : d + 1 ≤ D := (iffLt d).mpr hcond
    have hn : m₂ (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) := by
      unfold dir74N
      rw [hK.read (by omega) (by omega) (by omega)]
      exact nC
    unfold p34DeltaBody
    mstep addConstCell_spec hc
    refine MemSpec.mono (p34DeltaTest_spec (d := d + 1) ctrl cells
      (lt_of_le_of_lt (Nat.pow_le_pow_left hd1 14) fit) nFit (by cell_read)
      (by unfold dir74N at hn ⊢; cell_read)) ?_
    rintro k₃ m₃ ⟨f₃, c₃, K₃, hk₃⟩
    refine ⟨d + 1, ⟨hd1, c₃, f₃, ?_⟩, by omega, ?_⟩
    · exact (hK.trans (Keeps.cellUpdate m₂ _ (by omega) (Or.inr ⟨le_rfl, by omega⟩))).trans
        (K₃.mono le_rfl (by omega) le_rfl)
    · have : 52 * (D - (d + 1)) + 52 = 52 * (D - d) := by omega
      omega
  · rintro k₂ m₂ ⟨g, ⟨hg, hc, hf, hK⟩, hzero, hk₂⟩
    have hnot : ¬ g ^ 14 < n := by
      intro h
      have e := Value.word.inj (Option.some.inj (hf.symm.trans hzero))
      simp only [h, ↓reduceIte] at e
      exact ofNat_word_ne_zero one_pos (by omega) e
    have hgD : g = D := le_antisymm hg ((iffLe g).mpr (not_lt.mp hnot))
    subst hgD
    have hn : m₂ (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := by
      rw [hK.read (by omega) (by omega) (by omega)]; exact nC
    unfold dir74N
    mstep copyWordCell_spec hc
    mstep mulCells_spec (by cell_read) (by cell_read)
    mstep wordOpCells_spec (by cell_read) (by cell_read) (eval_lt_ofNat nFit sqFit)
    refine MemSpec.bind (p34_rhoSelect_spec ctrl cells (by cell_read) (by cell_read)
      (by cell_read)) ?_
    rintro k₄ m₄ ⟨rfl, hk₄⟩
    mlast copyWordCell_spec (by cell_read)
    refine ⟨by cell_read, by cell_read, by cell_read, ?_, by omega⟩
    intro i hi hiC h1 h2 h3
    simp (disch := omega) only [cellUpdate_other]
    exact hK.read hi (by omega) (by omega)

public theorem p34DeltaProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 8 ≤ 192) (nCell : Holds m dir74N n) :
    MemSpec (p34DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p34Delta n) ∧ Holds m' dir74Rho (p34Rho n) ∧
      Holds m' dir74A (p34A n) ∧ Delta74Frame C m m' ∧ k ≤ 52 * p34Delta n + 78 :=
  p34DeltaProgram_spec ctrl (p34Delta_word_fit n) (delta74_cells_fit n) nCell

end Machine

section Threshold

public theorem p34t_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    24 * Nat.clog 2 (n + 2) < p34Delta n :=
  (p31t_threshold hn).trans_le (p31Delta_le_p34Delta n)

public theorem p34t_exists_threshold :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → 24 * Nat.clog 2 (n + 2) < p34Delta n :=
  ⟨p31tN0, fun _ hn ↦ p34t_threshold hn⟩

public theorem p34t_smallFlag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p34Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr (p34t_threshold hn)

public theorem p34t_main_of_p31_main {n : ℕ} (h : smallFlag74 n (p31Delta n) = 0) :
    smallFlag74 n (p34Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr
    ((smallFlag74_eq_zero_iff.mp h).trans_le (p31Delta_le_p34Delta n))

public theorem p34t_smallFlag_zero : smallFlag74 0 (p34Delta 0) = 1 := by
  rw [p34Delta_zero]
  exact smallFlag74_delta_zero 0

public theorem p34t_smallFlag_one : smallFlag74 1 (p34Delta 1) = 1 := by
  have h : p34Delta 1 ≤ 1 := p34Delta_le_self 1
  have : 0 < Nat.clog 2 (1 + 2) := Nat.clog_pos (by norm_num) (by norm_num)
  rw [smallFlag74_eq_le, ite_eq_left_iff]
  omega

section mainPath
variable {n : ℕ} (h : smallFlag74 n (p34Delta n) = 0)
include h

public theorem p34t_main_clog_lt : 24 * Nat.clog 2 (n + 2) < p34Delta n :=
  smallFlag74_eq_zero_iff.mp h

public theorem p34t_main_clog_le : 24 * Nat.clog 2 (n + 2) ≤ p34Delta n :=
  (p34t_main_clog_lt h).le

public theorem p34t_main_delta_ge : 25 ≤ p34Delta n := by
  have := p34t_main_clog_lt h
  have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

public theorem p34t_main_n_gt_pow : 24 ^ 14 < n := by
  have d := p34t_main_delta_ge h
  have n1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [p34Delta_zero] at d; omega
    · exact h0
  have lt := p34Delta_pred_pow_lt n1
  have : 24 ^ 14 ≤ (p34Delta n - 1) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  omega

public theorem p34t_main_two_le : 2 ≤ n := by
  have := p34t_main_n_gt_pow h
  have : (2 : ℕ) ≤ 24 ^ 14 := by norm_num
  omega

public theorem p34t_main_pos : 0 < n := by
  have := p34t_main_two_le h
  omega

public theorem p34t_main_sq_le : p34Delta n ^ 2 ≤ n := by
  have d := p34t_main_delta_ge h
  have lt := p34Delta_pred_pow_lt (by have := p34t_main_two_le h; omega : 1 ≤ n)
  obtain ⟨e, he⟩ : ∃ e, e = p34Delta n - 1 := ⟨_, rfl⟩
  have hΔ : p34Delta n = e + 1 := by omega
  rw [← he] at lt
  rw [hΔ]
  have e24 : 24 ≤ e := by omega
  have h3 : (e + 1) ^ 2 ≤ e ^ 3 := by nlinarith
  have h14 : e ^ 3 ≤ e ^ 14 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

public theorem p34t_main_rho_eq : p34Rho n = p34Delta n ^ 2 :=
  min_eq_right (p34t_main_sq_le h)

public theorem p34t_main_rho_pos : 0 < p34Rho n :=
  p34Rho_pos (by have := p34t_main_two_le h; omega)

public theorem p34t_main_four_delta_succ_le : 4 * p34Delta n + 1 ≤ n := by
  have d25 := p34t_main_delta_ge h
  have sq := p34t_main_sq_le h
  have : 25 * p34Delta n ≤ p34Delta n ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ d25
  omega

public theorem p34t_main_sampler_pos_le : 0 < n ∧ 0 < p34Rho n ∧ p34Rho n ≤ n :=
  ⟨p34t_main_pos h, p34t_main_rho_pos h, p34Rho_le_self n⟩

end mainPath

public theorem p34t_bits_le_seg (n : ℕ) : (5 * p34Delta n + 1) * (73 * n) ≤ seg n := by
  have d := p34Delta_le_self n
  have q := quadratic_le_seg n
  have : (5 * p34Delta n + 1) * (73 * n) ≤ (5 * n + 1) * (73 * n) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem p34Delta_lt_word (n : ℕ) : p34Delta n < 2 ^ wordWidth 96 n := by
  have := p34Delta_le_self n
  have := low_le_seg n
  have := seg_lt n
  omega

public theorem p34t_smallFlagProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2)))
    (dCell : Holds m dir74Delta (p34Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small (smallFlag74 n (p34Delta n)) ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  obtain ⟨cells, -, -, lFit⟩ := setup74_word_fits n
  exact smallFlag74Program_spec ctrl cells lFit (p34Delta_lt_word n) lCell dCell

public theorem p34t_smallFlagProgram_spec_main {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (hn : p31tN0 ≤ n)
    (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2))) (dCell : Holds m dir74Delta (p34Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 0 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p34t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p34t_smallFlag_of_threshold hn ▸ h, f, hk⟩

public theorem p34t_smallFlagProgram_spec_zero {C : ℕ} {m : Mem (wordWidth 96 0)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (0 + 2)))
    (dCell : Holds m dir74Delta (p34Delta 0)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 1 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p34t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p34t_smallFlag_zero ▸ h, f, hk⟩

end Threshold

section Patch

public structure SetupDir34 {w : ℕ} (m : Mem w) (n : ℕ) : Prop where
  dir : Dir74 m n (p34Delta n)
  width : Holds m dir74Width (wordWidth 96 n)
  rho : Holds m dir74Rho (p34Rho n)
  A : Holds m dir74A (p34A n)
  bits : Holds m dir74Bits ((5 * p34Delta n + 1) * (73 * n))
  small : Holds m dir74Small (smallFlag74 n (p34Delta n))

public theorem SetupDir34.rho_sq {w n : ℕ} {m : Mem w} (s : SetupDir34 m n)
    (main : smallFlag74 n (p34Delta n) = 0) :
    Holds m dir74Rho (p34Delta n ^ 2) ∧ Holds m dir74A (p34Delta n ^ 2) := by
  have e := p34t_main_rho_eq main
  refine ⟨?_, ?_⟩
  · rw [← e]; exact s.rho
  · rw [← e]; exact s.A

public theorem SetupDir34.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir34 m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir34 m' n := by
  have rd : ∀ {a v : ℕ}, Holds m a v → 192 ≤ a → a < 256 → Holds m' a v := fun hv la ua ↦
    Holds.of_same hv s (by unfold cstackBase at fits; omega) (by unfold low74Dir; omega)
      (by unfold cstackBase; omega)
  exact ⟨h.dir.of_same s fits, rd h.width (by decide) (by decide),
    rd h.rho (by decide) (by decide), rd h.A (by decide) (by decide),
    rd h.bits (by decide) (by decide), rd h.small (by decide) (by decide)⟩

private theorem p34_holds_of_eq {w a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (e : m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) : Holds m' a v :=
  e.trans h

local macro "p34_omega" : tactic => `(tactic| first
  | omega
  | ((simp only [dir74Relocated, dir74N, dir74Clog, dir74Seg, dir74Delta, dir74Width, dir74Rho,
      dir74A, dir74Bits, dir74Small, dir74E, cstackBase] at *) <;> omega))

@[expose] public def pr34Patch (C : ℕ) : Stmt :=
  .seq (p34DeltaProgram C) (.seq (setup74Bits C) (smallFlag74Program C))

@[expose] public def pr34PatchSteps (n : ℕ) : ℕ := 52 * p34Delta n + 128

public theorem pr34PatchSteps_le (n : ℕ) : pr34PatchSteps n ≤ 52 * n + 128 := by
  have := p34Delta_le_self n
  unfold pr34PatchSteps
  omega

public theorem pr34Patch_spec_gen {n C Δ : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (dir : Dir74 m n Δ) (width : Holds m dir74Width (wordWidth 96 n)) :
    MemSpec (pr34Patch C) m fun k m' ↦
      SetupDir34 m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr34PatchSteps n := by
  obtain ⟨cells, -, -, lFit⟩ := setup74_word_fits n
  have dFit := p34Delta_lt_word n
  obtain ⟨dn, dc, ds, -, db⟩ := dir
  have nCell : Holds m dir74N n := dn
  unfold pr34Patch pr34PatchSteps
  refine MemSpec.bind (p34DeltaProgram_spec_word ctrl nCell) ?_
  rintro k₁ m₁ ⟨d196, r198, a199, F₁, hk₁⟩
  have n₁ : Holds m₁ dir74N n := p34_holds_of_eq nCell
    (F₁ dir74N (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega))
  refine MemSpec.bind (setup74Bits_spec ctrl cells n₁ d196) ?_
  rintro k₂ m₂ ⟨b200, F₂, rfl⟩
  have F₂₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta →
      i ≠ dir74Rho → i ≠ dir74A → i ≠ dir74Bits →
      m₂ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i hi hC h1 h2 h3 h4 ↦ (F₂ i hi hC h4).trans (F₁ i hi hC h1 h2 h3)
  have l₂ : Holds m₂ dir74Clog (Nat.clog 2 (n + 2)) := p34_holds_of_eq (v := _) dc
    (F₂₁ dir74Clog (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega))
  have d₂ : Holds m₂ dir74Delta (p34Delta n) :=
    p34_holds_of_eq d196 (F₂ dir74Delta (by p34_omega) (by p34_omega) (by p34_omega))
  refine MemSpec.mono (smallFlag74Program_spec (by omega) cells lFit dFit l₂ d₂) ?_
  rintro k₃ m₃ ⟨s209, F₃, rfl⟩
  have G₂ : ∀ i, i < 2 ^ wordWidth 96 n → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Small →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m₂ (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i hi hC h ↦ F₃ i hi (by omega) h
  have G₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Bits →
      i ≠ dir74Small →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m₁ (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i hi hC h1 h2 ↦ (G₂ i hi hC h2).trans (F₂ i hi hC h1)
  have G : Pr31PatchFrame C m m₃ :=
    fun i hi hC h1 h2 h3 h4 h5 ↦ (G₂ i hi hC h5).trans (F₂₁ i hi hC h1 h2 h3 h4)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩, ?_, ?_, ?_, ?_, s209⟩, G, by omega⟩
  · exact p34_holds_of_eq nCell (G dir74N (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega))
  · exact p34_holds_of_eq (v := Nat.clog 2 (n + 2)) dc (G dir74Clog (by p34_omega)
      (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega))
  · exact p34_holds_of_eq (v := seg n) ds (G dir74Seg (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega))
  · exact p34_holds_of_eq d196 (G₁ dir74Delta (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega))
  · have := r.index_lt
    unfold region74Count at this
    refine p34_holds_of_eq (a := dir74Base r) (v := regionBase n r) (db r) ?_
    unfold dir74Base
    exact G _ (by omega) (by omega) (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega)
  · exact p34_holds_of_eq width (G dir74Width (by p34_omega) (by p34_omega)
      (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega) (by p34_omega))
  · exact p34_holds_of_eq r198 (G₁ dir74Rho (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega))
  · exact p34_holds_of_eq a199 (G₁ dir74A (by p34_omega) (by p34_omega) (by p34_omega)
      (by p34_omega))
  · exact p34_holds_of_eq b200 (G₂ dir74Bits (by p34_omega) (by p34_omega) (by p34_omega))

public theorem pr34Frame_same_low {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 0 C m m' :=
  fun i fi _ ui ↦ f i fi (Or.inl ui) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem pr34Frame_same_head {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 192 196 m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem pr34Frame_same_width {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same dir74Width (dir74Width + 1) m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by p34_omega)) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem pr34Frame_same_mid {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 201 209 m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem pr34Frame_same_hi {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 210 cstackBase m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem pr34Frame_same_above {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') (top : ℕ) : Same cstackBase top m m' :=
  fun i fi li _ ↦ f i fi (Or.inr (by p34_omega)) (by p34_omega) (by p34_omega) (by p34_omega)
    (by p34_omega) (by p34_omega)

public theorem dir31Extra_of_pr34Frame {w n C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (d : Dir31Extra m n) (f : Pr31PatchFrame C m m') (fits : 221 ≤ 2 ^ w) :
    Dir31Extra m' n :=
  d.of_same (pr34Frame_same_hi ctrl f) (by norm_num) (by unfold cstackBase; norm_num) fits

public theorem pr34Patch_spec {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir31 m n) :
    MemSpec (pr34Patch C) m fun k m' ↦
      SetupDir34 m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr34PatchSteps n :=
  pr34Patch_spec_gen ctrl setup.dir setup.width

public theorem pr34Patch_spec_X {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir31X m n) :
    MemSpec (pr34Patch C) m fun k m' ↦
      SetupDir34 m' n ∧ Dir31Extra m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr34PatchSteps n := by
  have fits : 221 ≤ 2 ^ wordWidth 96 n := by
    have := delta74_cells_fit n
    omega
  refine MemSpec.mono (pr34Patch_spec ctrl setup.toSetupDir31) ?_
  rintro k m' ⟨s, f, hk⟩
  exact ⟨s, dir31Extra_of_pr34Frame ctrl setup.extra f fits, f, hk⟩

end Patch

end BeyondImp034Param

#print axioms BeyondImp034Param.p34_exists
#print axioms BeyondImp034Param.p34Delta_le_iff
#print axioms BeyondImp034Param.le_p34Delta_pow
#print axioms BeyondImp034Param.lt_p34Delta_iff
#print axioms BeyondImp034Param.p34Delta_eq_iff
#print axioms BeyondImp034Param.p34Delta_zero
#print axioms BeyondImp034Param.p34Delta_pos
#print axioms BeyondImp034Param.p34Delta_pred_pow_lt
#print axioms BeyondImp034Param.p34Delta_le_self
#print axioms BeyondImp034Param.p34Delta_mono
#print axioms BeyondImp034Param.p34Delta_eq_nthRoot
#print axioms BeyondImp034Param.p34Delta_pow_le
#print axioms BeyondImp034Param.p34Rho_le_self
#print axioms BeyondImp034Param.p34Rho_le_sq
#print axioms BeyondImp034Param.p34Rho_pos
#print axioms BeyondImp034Param.p31Delta_le_p34Delta
#print axioms BeyondImp034Param.p31Rho_le_p34Rho
#print axioms BeyondImp034Param.p34_Y_pow
#print axioms BeyondImp034Param.p34_Y_nonneg
#print axioms BeyondImp034Param.p34_one_le_Y
#print axioms BeyondImp034Param.p34_Y_le_iff
#print axioms BeyondImp034Param.p34Delta_ge_Y
#print axioms BeyondImp034Param.p34Delta_eq_ceil
#print axioms BeyondImp034Param.p34Delta_lt_Y_add_one
#print axioms BeyondImp034Param.p34Delta_le_two_Y
#print axioms BeyondImp034Param.p34Rho_ge_Ysq
#print axioms BeyondImp034Param.p34Rho_le_four_Ysq
#print axioms BeyondImp034Param.p34_Y_pow27
#print axioms BeyondImp034Param.p34Delta_word_fit
#print axioms BeyondImp034Param.p34DeltaTest_spec
#print axioms BeyondImp034Param.p34DeltaProgram_spec
#print axioms BeyondImp034Param.p34DeltaProgram_spec_word
#print axioms BeyondImp034Param.p34t_threshold
#print axioms BeyondImp034Param.p34t_exists_threshold
#print axioms BeyondImp034Param.p34t_smallFlag_of_threshold
#print axioms BeyondImp034Param.p34t_main_of_p31_main
#print axioms BeyondImp034Param.p34t_smallFlag_zero
#print axioms BeyondImp034Param.p34t_smallFlag_one
#print axioms BeyondImp034Param.p34t_main_clog_lt
#print axioms BeyondImp034Param.p34t_main_clog_le
#print axioms BeyondImp034Param.p34t_main_delta_ge
#print axioms BeyondImp034Param.p34t_main_n_gt_pow
#print axioms BeyondImp034Param.p34t_main_two_le
#print axioms BeyondImp034Param.p34t_main_pos
#print axioms BeyondImp034Param.p34t_main_sq_le
#print axioms BeyondImp034Param.p34t_main_rho_eq
#print axioms BeyondImp034Param.p34t_main_rho_pos
#print axioms BeyondImp034Param.p34t_main_four_delta_succ_le
#print axioms BeyondImp034Param.p34t_main_sampler_pos_le
#print axioms BeyondImp034Param.p34t_bits_le_seg
#print axioms BeyondImp034Param.p34Delta_lt_word
#print axioms BeyondImp034Param.p34t_smallFlagProgram_spec_word
#print axioms BeyondImp034Param.p34t_smallFlagProgram_spec_main
#print axioms BeyondImp034Param.p34t_smallFlagProgram_spec_zero
#print axioms BeyondImp034Param.SetupDir34.rho_sq
#print axioms BeyondImp034Param.SetupDir34.of_same
#print axioms BeyondImp034Param.pr34PatchSteps_le
#print axioms BeyondImp034Param.pr34Patch_spec_gen
#print axioms BeyondImp034Param.pr34Frame_same_low
#print axioms BeyondImp034Param.pr34Frame_same_head
#print axioms BeyondImp034Param.pr34Frame_same_width
#print axioms BeyondImp034Param.pr34Frame_same_mid
#print axioms BeyondImp034Param.pr34Frame_same_hi
#print axioms BeyondImp034Param.pr34Frame_same_above
#print axioms BeyondImp034Param.dir31Extra_of_pr34Frame
#print axioms BeyondImp034Param.pr34Patch_spec
#print axioms BeyondImp034Param.pr34Patch_spec_X
