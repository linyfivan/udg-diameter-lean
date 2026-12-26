module

public import Imp13SetupAudit
public import Imp12Param31ThresholdAudit
public import BeyondImp035ParamAudit
public import BeyondImp036ParamAudit
public import BeyondImp037ParamAudit
public import Static74Audit

set_option autoImplicit false

namespace BeyondImp038Param

open BaselineAudit ImproveAudit BeyondImp035Param BeyondImp036Param BeyondImp037Param UDG.Ram

section Params

public theorem p38_exists (n : ℕ) : ∃ d : ℕ, n ≤ d ^ 8 :=
  ⟨n, Nat.le_self_pow (by norm_num) n⟩

@[expose] public def p38Delta (n : ℕ) : ℕ := Nat.find (p38_exists n)

@[expose] public def p38Rho (n : ℕ) : ℕ := min n (p38Delta n ^ 2)

@[expose] public def p38A (n : ℕ) : ℕ := p38Rho n

public theorem p38Delta_le_iff {n d : ℕ} : p38Delta n ≤ d ↔ n ≤ d ^ 8 := by
  unfold p38Delta
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    exact h.trans (Nat.pow_le_pow_left hm 8)
  · intro h
    exact ⟨d, le_rfl, h⟩

public theorem le_p38Delta_pow (n : ℕ) : n ≤ p38Delta n ^ 8 := p38Delta_le_iff.mp le_rfl

public theorem lt_p38Delta_iff {n d : ℕ} : d < p38Delta n ↔ d ^ 8 < n := by
  rw [← not_le, p38Delta_le_iff, not_le]

public theorem p38Delta_eq_iff {n d : ℕ} :
    p38Delta n = d ↔ n ≤ d ^ 8 ∧ ∀ e, e < d → e ^ 8 < n := by
  constructor
  · rintro rfl
    exact ⟨le_p38Delta_pow n, fun e he ↦ lt_p38Delta_iff.mp he⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm (p38Delta_le_iff.mpr h1)
    by_contra hc
    exact absurd (h2 _ (not_le.mp hc)) (not_lt.mpr (le_p38Delta_pow n))

public theorem p38Delta_zero : p38Delta 0 = 0 :=
  Nat.le_zero.mp (p38Delta_le_iff.mpr (Nat.zero_le _))

public theorem p38Delta_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p38Delta n :=
  lt_p38Delta_iff.mpr (by simp; omega)

public theorem p38Delta_pred_pow_lt {n : ℕ} (hn : 1 ≤ n) : (p38Delta n - 1) ^ 8 < n :=
  lt_p38Delta_iff.mp (by have := p38Delta_pos hn; omega)

public theorem p38Delta_le_self (n : ℕ) : p38Delta n ≤ n :=
  p38Delta_le_iff.mpr (Nat.le_self_pow (by norm_num) n)

public theorem p38Delta_mono : Monotone p38Delta :=
  fun _ _ h ↦ p38Delta_le_iff.mpr (h.trans (le_p38Delta_pow _))

public theorem p38Delta_eq_nthRoot {n : ℕ} (hn : 1 ≤ n) :
    p38Delta n = Nat.nthRoot 8 (n - 1) + 1 := by
  rw [p38Delta_eq_iff]
  refine ⟨?_, fun e he ↦ ?_⟩
  · have := Nat.lt_pow_nthRoot_add_one (by norm_num : 8 ≠ 0) (n - 1)
    omega
  · have h1 : e ≤ Nat.nthRoot 8 (n - 1) := by omega
    have h2 : Nat.nthRoot 8 (n - 1) ^ 8 ≤ n - 1 :=
      Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
    have h3 := Nat.pow_le_pow_left h1 8
    omega

public theorem p38Delta_pow_le (n : ℕ) : p38Delta n ^ 8 ≤ 2 ^ 8 * n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p38Delta_zero]; norm_num
  · have hpos := p38Delta_pos hn
    rcases Nat.lt_or_ge (p38Delta n) 2 with h1 | h2
    · have : p38Delta n = 1 := by omega
      rw [this]; norm_num; omega
    · calc p38Delta n ^ 8 ≤ (2 * (p38Delta n - 1)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
        _ = 2 ^ 8 * (p38Delta n - 1) ^ 8 := mul_pow _ _ _
        _ ≤ 2 ^ 8 * n := Nat.mul_le_mul_left _ (p38Delta_pred_pow_lt hn).le

public theorem p38Rho_le_self (n : ℕ) : p38Rho n ≤ n := min_le_left _ _

public theorem p38Rho_le_sq (n : ℕ) : p38Rho n ≤ p38Delta n ^ 2 := min_le_right _ _

public theorem p38Rho_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p38Rho n := by
  unfold p38Rho
  have := p38Delta_pos hn
  have : 1 ≤ p38Delta n ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

public theorem p37Delta_le_p38Delta (n : ℕ) : p37Delta n ≤ p38Delta n := by
  rw [p37Delta_le_iff]
  rcases Nat.eq_zero_or_pos (p38Delta n) with h0 | hp
  · have := le_p38Delta_pow n
    rw [h0, zero_pow (by norm_num)] at this
    omega
  · exact (le_p38Delta_pow n).trans (Nat.pow_le_pow_right hp (by norm_num))

public theorem p37Rho_le_p38Rho (n : ℕ) : p37Rho n ≤ p38Rho n := by
  unfold p37Rho p38Rho
  exact min_le_min le_rfl (Nat.pow_le_pow_left (p37Delta_le_p38Delta n) 2)

public theorem p31Delta_le_p38Delta (n : ℕ) : p31Delta n ≤ p38Delta n :=
  (p31Delta_le_p37Delta n).trans (p37Delta_le_p38Delta n)

public theorem p31Rho_le_p38Rho (n : ℕ) : p31Rho n ≤ p38Rho n :=
  (p31Rho_le_p37Rho n).trans (p37Rho_le_p38Rho n)

public theorem p38_Y_pow (n : ℕ) : (((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 8) = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

public theorem p38_Y_nonneg (n : ℕ) : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by positivity

public theorem p38_one_le_Y {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

public theorem p38_Y_le_iff (n d : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ d ↔ n ≤ d ^ 8 := by
  rw [← pow_le_pow_iff_left₀ (p38_Y_nonneg n) (Nat.cast_nonneg d) (by norm_num : (8 : ℕ) ≠ 0),
    p38_Y_pow]
  exact_mod_cast Iff.rfl

public theorem p38Delta_ge_Y (n : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ p38Delta n :=
  (p38_Y_le_iff n _).mpr (le_p38Delta_pow n)

public theorem p38Delta_eq_ceil (n : ℕ) : p38Delta n = ⌈(n : ℝ) ^ ((1 : ℝ) / 8)⌉₊ :=
  le_antisymm (p38Delta_le_iff.mpr ((p38_Y_le_iff n _).mp (Nat.le_ceil _)))
    (Nat.ceil_le.mpr (p38Delta_ge_Y n))

public theorem p38Delta_lt_Y_add_one (n : ℕ) :
    (p38Delta n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 8) + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p38Delta_zero]; norm_num
  · have hpos := p38Delta_pos hn
    have h := p38Delta_pred_pow_lt hn
    have hlt : ((p38Delta n - 1 : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 8) := by
      by_contra hc
      exact absurd ((p38_Y_le_iff n _).mp (not_lt.mp hc)) (not_le.mpr h)
    rw [Nat.cast_sub hpos] at hlt
    push_cast at hlt
    linarith

public theorem p38Delta_le_two_Y {n : ℕ} (hn : 1 ≤ n) :
    (p38Delta n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
  have := p38Delta_lt_Y_add_one n
  have := p38_one_le_Y hn
  linarith

public theorem p38Rho_ge_Ysq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 ≤ p38Rho n := by
  set Y := (n : ℝ) ^ ((1 : ℝ) / 8) with hY
  have hY1 : 1 ≤ Y := p38_one_le_Y hn
  have h8 : Y ^ 8 = n := p38_Y_pow n
  unfold p38Rho
  rw [Nat.cast_min, le_min_iff]
  constructor
  · rw [← h8]
    exact pow_le_pow_right₀ hY1 (by norm_num)
  · push_cast
    exact pow_le_pow_left₀ (by linarith) (p38Delta_ge_Y n) 2

public theorem p38Rho_le_four_Ysq {n : ℕ} (hn : 1 ≤ n) :
    (p38Rho n : ℝ) ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by
  have h1 : (p38Rho n : ℝ) ≤ (p38Delta n : ℝ) ^ 2 := by exact_mod_cast p38Rho_le_sq n
  have h2 := p38Delta_le_two_Y hn
  have h3 := p38Delta_ge_Y n
  have h0 := p38_Y_nonneg n
  calc (p38Rho n : ℝ) ≤ (p38Delta n : ℝ) ^ 2 := h1
    _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring

public theorem p38_Y_pow15 (n : ℕ) :
    ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 15 = (n : ℝ) ^ ((15 : ℝ) / 8) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

end Params

section Machine

local macro "p38_frame_close" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact Keeps.refl _ _ _ _
  | refine Keeps.update ?_ (by omega) (by omega))))

private theorem p38_eval_lt_pow8 {w x n : ℕ} (fit : x ^ 8 < 2 ^ w) (nFit : n < 2 ^ w) :
    evalWordBinary .lt
      (.word (BitVec.ofNat w (x * x * (x * x) * (x * x * (x * x)))))
      (.word (BitVec.ofNat w n)) =
      some (.word (BitVec.ofNat w (if x ^ 8 < n then 1 else 0))) := by
  have e : x * x * (x * x) * (x * x * (x * x)) = x ^ 8 := by
    ring
  rw [e]
  exact eval_lt_ofNat fit nFit

@[expose] public def p38DeltaTest (C : ℕ) : Stmt :=
  .seq (mulCells (C + 1) C C)
  (.seq (mulCells (C + 2) (C + 1) (C + 1))
  (.seq (mulCells (C + 3) (C + 2) (C + 2))
    (wordOpCells .lt (C + 5) (C + 3) dir74N)))

@[expose] public def p38DeltaBody (C : ℕ) : Stmt :=
  .seq (addConstCell C C 1) (p38DeltaTest C)

@[expose] public def p38DeltaProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 C)
  (.seq (p38DeltaTest C)
  (.seq (whileCell (C + 5) (p38DeltaBody C))
  (.seq (copyWordCell C dir74Delta)
  (.seq (mulCells (C + 6) C C)
  (.seq (wordOpCells .lt (C + 7) dir74N (C + 6))
  (.seq (iteCell (C + 7) (copyWordCell (C + 6) dir74Rho) (copyWordCell dir74N dir74Rho))
    (copyWordCell dir74Rho dir74A)))))))

public theorem p38Delta_word_fit (n : ℕ) : p38Delta n ^ 8 < 2 ^ wordWidth 96 n := by
  have h1 := p38Delta_pow_le n
  have h2 := quadratic_le_seg n
  have h3 := segments_fit n
  have h4 : 2 ^ 8 * n < 256 * (512 * (n + 2) ^ 2) := by nlinarith
  calc p38Delta n ^ 8 ≤ 2 ^ 8 * n := h1
    _ < 256 * (512 * (n + 2) ^ 2) := h4
    _ ≤ 256 * seg n := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ wordWidth 96 n := h3

public theorem p38DeltaTest_spec {w C d n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (fit : d ^ 8 < 2 ^ w) (nFit : n < 2 ^ w)
    (dCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)))
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p38DeltaTest C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 8 < n then 1 else 0))) ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      Keeps 0 (C + 1) (C + 8) m m' ∧ k = 28 := by
  unfold p38DeltaTest
  unfold dir74N at nCell ⊢
  mstep mulCells_spec dCell dCell
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast wordOpCells_spec (by cell_read) (by cell_read) (p38_eval_lt_pow8 fit nFit)
  refine ⟨by cell_read, by cell_read, ?_, rfl⟩
  p38_frame_close

private theorem p38_rhoSelect_spec {w C n s : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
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

public theorem p38DeltaProgram_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (fit : p38Delta n ^ 8 < 2 ^ w) (cells : 256 ≤ 2 ^ w)
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p38DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p38Delta n) ∧ Holds m' dir74Rho (p38Rho n) ∧
      Holds m' dir74A (p38A n) ∧ Delta74Frame C m m' ∧ k ≤ 52 * p38Delta n + 78 := by
  have nFit : n < 2 ^ w := lt_of_le_of_lt (le_p38Delta_pow n) fit
  have hρ : p38Rho n =
      if n < p38Delta n * p38Delta n then n else p38Delta n * p38Delta n := by
    unfold p38Rho
    split_ifs with h
    · rw [sq]; exact min_eq_left h.le
    · rw [sq]; exact min_eq_right (not_lt.mp h)
  have sqFit : p38Delta n * p38Delta n < 2 ^ w := by
    rcases Nat.eq_zero_or_pos (p38Delta n) with h0 | hp
    · rw [h0]; omega
    · calc p38Delta n * p38Delta n = p38Delta n ^ 2 := (sq _).symm
        _ ≤ p38Delta n ^ 8 := Nat.pow_le_pow_right hp (by norm_num)
        _ < 2 ^ w := fit
  have iffLt := fun d : ℕ ↦ lt_p38Delta_iff (d := d) (n := n)
  have iffLe := fun d : ℕ ↦ p38Delta_le_iff (d := d) (n := n)
  unfold p38A
  rw [hρ]
  clear hρ
  generalize p38Delta n = D at fit iffLt iffLe sqFit ⊢
  have nC : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := nCell
  unfold p38DeltaProgram Delta74Frame Holds dir74Delta dir74Rho dir74A
  mstep storeConstCell_spec
  refine MemSpec.bind (p38DeltaTest_spec (d := 0) ctrl cells
    (by rw [zero_pow (by norm_num)]; omega) nFit (by cell_read)
    (by unfold dir74N; cell_read)) ?_
  rintro k₁ m₁ ⟨f₁, c₁, K₁, hk₁⟩
  have K₀ : Keeps 0 C (C + 8) m m₁ :=
    (Keeps.cellUpdate m _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
      (K₁.mono le_rfl (by omega) le_rfl)
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun d m' ↦ d ≤ D ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 8 < n then 1 else 0))) ∧
      Keeps 0 C (C + 8) m m')
    (fun d ↦ D - d) (fun d ↦ 52 * (D - d)) (by omega) (fun _ _ h ↦ ⟨_, h.2.2.1⟩) ?_
    (g := 0) ⟨by omega, c₁, f₁, K₀⟩) ?_
  · rintro d m₂ v ⟨hd, hc, hf, hK⟩ hv hz
    have hcond : d ^ 8 < n := by
      by_contra h
      rw [hf] at hv
      simp only [h, ↓reduceIte] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    have hd1 : d + 1 ≤ D := (iffLt d).mpr hcond
    have hn : m₂ (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) := by
      unfold dir74N
      rw [hK.read (by omega) (by omega) (by omega)]
      exact nC
    unfold p38DeltaBody
    mstep addConstCell_spec hc
    refine MemSpec.mono (p38DeltaTest_spec (d := d + 1) ctrl cells
      (lt_of_le_of_lt (Nat.pow_le_pow_left hd1 8) fit) nFit (by cell_read)
      (by unfold dir74N at hn ⊢; cell_read)) ?_
    rintro k₃ m₃ ⟨f₃, c₃, K₃, hk₃⟩
    refine ⟨d + 1, ⟨hd1, c₃, f₃, ?_⟩, by omega, ?_⟩
    · exact (hK.trans (Keeps.cellUpdate m₂ _ (by omega) (Or.inr ⟨le_rfl, by omega⟩))).trans
        (K₃.mono le_rfl (by omega) le_rfl)
    · have : 52 * (D - (d + 1)) + 52 = 52 * (D - d) := by omega
      omega
  · rintro k₂ m₂ ⟨g, ⟨hg, hc, hf, hK⟩, hzero, hk₂⟩
    have hnot : ¬ g ^ 8 < n := by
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
    refine MemSpec.bind (p38_rhoSelect_spec ctrl cells (by cell_read) (by cell_read)
      (by cell_read)) ?_
    rintro k₄ m₄ ⟨rfl, hk₄⟩
    mlast copyWordCell_spec (by cell_read)
    refine ⟨by cell_read, by cell_read, by cell_read, ?_, by omega⟩
    intro i hi hiC h1 h2 h3
    simp (disch := omega) only [cellUpdate_other]
    exact hK.read hi (by omega) (by omega)

public theorem p38DeltaProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 8 ≤ 192) (nCell : Holds m dir74N n) :
    MemSpec (p38DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p38Delta n) ∧ Holds m' dir74Rho (p38Rho n) ∧
      Holds m' dir74A (p38A n) ∧ Delta74Frame C m m' ∧ k ≤ 52 * p38Delta n + 78 :=
  p38DeltaProgram_spec ctrl (p38Delta_word_fit n) (delta74_cells_fit n) nCell

end Machine

section Threshold

@[expose] public def p38tN0 : ℕ := 2 ^ 120

public theorem p38tN0_eq_p37tN0 : p38tN0 = p37tN0 := rfl

public theorem p38tN0_le_p31tN0 : p38tN0 ≤ p31tN0 := by
  rw [p38tN0_eq_p37tN0]
  exact p37tN0_le_p31tN0

public theorem p38t_threshold {n : ℕ} (hn : p38tN0 ≤ n) :
    24 * Nat.clog 2 (n + 2) < p38Delta n :=
  (p37t_threshold (by rw [← p38tN0_eq_p37tN0]; exact hn)).trans_le (p37Delta_le_p38Delta n)

public theorem p38t_threshold_p31tN0 {n : ℕ} (hn : p31tN0 ≤ n) :
    24 * Nat.clog 2 (n + 2) < p38Delta n :=
  (p37t_threshold_p31tN0 hn).trans_le (p37Delta_le_p38Delta n)

public theorem p38t_exists_threshold :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → 24 * Nat.clog 2 (n + 2) < p38Delta n :=
  ⟨p38tN0, fun _ hn ↦ p38t_threshold hn⟩

public theorem p38t_smallFlag_of_threshold {n : ℕ} (hn : p38tN0 ≤ n) :
    smallFlag74 n (p38Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr (p38t_threshold hn)

public theorem p38t_main_of_p31_main {n : ℕ} (h : smallFlag74 n (p31Delta n) = 0) :
    smallFlag74 n (p38Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr
    ((smallFlag74_eq_zero_iff.mp h).trans_le (p31Delta_le_p38Delta n))

public theorem p38t_main_of_p37_main {n : ℕ} (h : smallFlag74 n (p37Delta n) = 0) :
    smallFlag74 n (p38Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr
    ((smallFlag74_eq_zero_iff.mp h).trans_le (p37Delta_le_p38Delta n))

public theorem p38t_smallFlag_zero : smallFlag74 0 (p38Delta 0) = 1 := by
  rw [p38Delta_zero]
  exact smallFlag74_delta_zero 0

public theorem p38t_smallFlag_one : smallFlag74 1 (p38Delta 1) = 1 := by
  have h : p38Delta 1 ≤ 1 := p38Delta_le_self 1
  have : 0 < Nat.clog 2 (1 + 2) := Nat.clog_pos (by norm_num) (by norm_num)
  rw [smallFlag74_eq_le, ite_eq_left_iff]
  omega

section mainPath
variable {n : ℕ} (h : smallFlag74 n (p38Delta n) = 0)
include h

public theorem p38t_main_clog_lt : 24 * Nat.clog 2 (n + 2) < p38Delta n :=
  smallFlag74_eq_zero_iff.mp h

public theorem p38t_main_clog_le : 24 * Nat.clog 2 (n + 2) ≤ p38Delta n :=
  (p38t_main_clog_lt h).le

public theorem p38t_main_delta_ge : 25 ≤ p38Delta n := by
  have := p38t_main_clog_lt h
  have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

public theorem p38t_main_n_gt_pow : 24 ^ 8 < n := by
  have d := p38t_main_delta_ge h
  have n1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [p38Delta_zero] at d; omega
    · exact h0
  have lt := p38Delta_pred_pow_lt n1
  have : 24 ^ 8 ≤ (p38Delta n - 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  omega

public theorem p38t_main_two_le : 2 ≤ n := by
  have := p38t_main_n_gt_pow h
  have : (2 : ℕ) ≤ 24 ^ 8 := by norm_num
  omega

public theorem p38t_main_pos : 0 < n := by
  have := p38t_main_two_le h
  omega

public theorem p38t_main_sq_le : p38Delta n ^ 2 ≤ n := by
  have d := p38t_main_delta_ge h
  have lt := p38Delta_pred_pow_lt (by have := p38t_main_two_le h; omega : 1 ≤ n)
  obtain ⟨e, he⟩ : ∃ e, e = p38Delta n - 1 := ⟨_, rfl⟩
  have hΔ : p38Delta n = e + 1 := by omega
  rw [← he] at lt
  rw [hΔ]
  have e24 : 24 ≤ e := by omega
  have h3 : (e + 1) ^ 2 ≤ e ^ 3 := by nlinarith
  have h8 : e ^ 3 ≤ e ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

public theorem p38t_main_rho_eq : p38Rho n = p38Delta n ^ 2 :=
  min_eq_right (p38t_main_sq_le h)

public theorem p38t_main_rho_pos : 0 < p38Rho n :=
  p38Rho_pos (by have := p38t_main_two_le h; omega)

public theorem p38t_main_four_delta_succ_le : 4 * p38Delta n + 1 ≤ n := by
  have d25 := p38t_main_delta_ge h
  have sq := p38t_main_sq_le h
  have : 25 * p38Delta n ≤ p38Delta n ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ d25
  omega

public theorem p38t_main_sampler_pos_le : 0 < n ∧ 0 < p38Rho n ∧ p38Rho n ≤ n :=
  ⟨p38t_main_pos h, p38t_main_rho_pos h, p38Rho_le_self n⟩

private theorem p38t_main_boot {a j : ℕ} (ha : a + 1 ≤ p38Delta n) (hj : 2 ^ j ≤ a ^ 8) :
    24 * (j + 1) < p38Delta n := by
  have lt := p38Delta_pred_pow_lt (by have := p38t_main_two_le h; omega : 1 ≤ n)
  have h1 : a ^ 8 ≤ (p38Delta n - 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have hl : j < Nat.clog 2 (n + 2) := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
  have := p38t_main_clog_lt h
  omega

public theorem p38t_main_delta_ge_505 : 505 ≤ p38Delta n := by
  have := p38t_main_boot h (a := 24) (j := 20) (p38t_main_delta_ge h) (by norm_num)
  omega

public theorem p38t_main_delta_ge_2137 : 2137 ≤ p38Delta n := by
  have h1 := p38t_main_boot h (a := 504) (j := 71) (p38t_main_delta_ge_505 h) (by norm_num)
  have h2 := p38t_main_boot h (a := 1728) (j := 86) (by omega) (by norm_num)
  have h3 := p38t_main_boot h (a := 2088) (j := 88) (by omega) (by norm_num)
  omega

public theorem p38t_main_n_gt_2136_pow : 2136 ^ 8 < n :=
  lt_p38Delta_iff.mp (by have := p38t_main_delta_ge_2137 h; omega)

end mainPath

private theorem p38t_pow_bound {j : ℕ} (hj : 12 ≤ j) : 24 * (8 * j + 9) < 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have big : 4096 ≤ 2 ^ j :=
      calc 4096 = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    rw [pow_succ]
    omega

private theorem p38t_clog_le_of {d b L : ℕ} (hd : d ≤ b) (hb : b ^ 8 + 2 ≤ 2 ^ L) :
    Nat.clog 2 (d ^ 8 + 2) ≤ L :=
  Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.pow_le_pow_left hd 8) 2).trans hb)

public theorem p38t_threshold_exact {n : ℕ} (hn : 2136 ^ 8 < n) :
    24 * Nat.clog 2 (n + 2) < p38Delta n := by
  have hd : 2136 < p38Delta n := lt_p38Delta_iff.mpr hn
  have hcl : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (p38Delta n ^ 8 + 2) :=
    Nat.clog_mono_right 2 (by have := le_p38Delta_pow n; omega)
  generalize p38Delta n = d at hd hcl ⊢
  rcases Nat.lt_or_ge d 4096 with h1 | h1
  · rcases Nat.lt_or_ge d 2234 with h2 | h2
    · have := p38t_clog_le_of (d := d) (b := 2233) (L := 89) (by omega) (by norm_num)
      omega
    · rcases Nat.lt_or_ge d 3159 with h3 | h3
      · have := p38t_clog_le_of (d := d) (b := 3158) (L := 93) (by omega) (by norm_num)
        omega
      · have := p38t_clog_le_of (d := d) (b := 4095) (L := 96) (by omega) (by norm_num)
        omega
  · have d0 : d ≠ 0 := by omega
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 d := ⟨_, rfl⟩
    have hlo : 2 ^ j ≤ d := hj ▸ Nat.pow_log_le_self 2 d0
    have hhi : d < 2 ^ (j + 1) := hj ▸ Nat.lt_pow_succ_log_self (by norm_num) d
    have j12 : 12 ≤ j := hj ▸ Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h8 : d ^ 8 < 2 ^ (8 * j + 8) := by
      have := Nat.pow_lt_pow_left hhi (by norm_num : (8 : ℕ) ≠ 0)
      rwa [← pow_mul, show (j + 1) * 8 = 8 * j + 8 by ring] at this
    have hL : Nat.clog 2 (d ^ 8 + 2) ≤ 8 * j + 9 := by
      apply Nat.clog_le_of_le_pow
      have one : 1 ≤ 2 ^ (8 * j + 8) := Nat.one_le_two_pow
      rw [show 8 * j + 9 = (8 * j + 8) + 1 by ring, pow_succ 2 (8 * j + 8)]
      omega
    have := p38t_pow_bound j12
    omega

public theorem p38t_main_iff {n : ℕ} : smallFlag74 n (p38Delta n) = 0 ↔ 2136 ^ 8 < n :=
  ⟨fun h ↦ p38t_main_n_gt_2136_pow h,
    fun hn ↦ smallFlag74_eq_zero_iff.mpr (p38t_threshold_exact hn)⟩

public theorem p38t_2136_pow_lt_p38tN0 : 2136 ^ 8 < p38tN0 := by
  unfold p38tN0; norm_num

public theorem p38t_bits_le_seg (n : ℕ) : (5 * p38Delta n + 1) * (73 * n) ≤ seg n := by
  have d := p38Delta_le_self n
  have q := quadratic_le_seg n
  have : (5 * p38Delta n + 1) * (73 * n) ≤ (5 * n + 1) * (73 * n) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem p38Delta_lt_word (n : ℕ) : p38Delta n < 2 ^ wordWidth 96 n := by
  have := p38Delta_le_self n
  have := low_le_seg n
  have := seg_lt n
  omega

public theorem p38t_smallFlagProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2)))
    (dCell : Holds m dir74Delta (p38Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small (smallFlag74 n (p38Delta n)) ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  obtain ⟨cells, -, -, lFit⟩ := setup74_word_fits n
  exact smallFlag74Program_spec ctrl cells lFit (p38Delta_lt_word n) lCell dCell

public theorem p38t_smallFlagProgram_spec_main {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (hn : p38tN0 ≤ n)
    (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2))) (dCell : Holds m dir74Delta (p38Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 0 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p38t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p38t_smallFlag_of_threshold hn ▸ h, f, hk⟩

public theorem p38t_smallFlagProgram_spec_zero {C : ℕ} {m : Mem (wordWidth 96 0)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (0 + 2)))
    (dCell : Holds m dir74Delta (p38Delta 0)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 1 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p38t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p38t_smallFlag_zero ▸ h, f, hk⟩

end Threshold

section Bridge

private theorem p38_succ_pow_eight_le_three {e : ℕ} (he : 2 ≤ e) :
    2 ^ 8 * (e + 1) ^ 8 ≤ 3 ^ 8 * e ^ 8 := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) 8

private theorem p38_succ_pow_eight_le_2137 {e : ℕ} (he : 2136 ≤ e) :
    2136 ^ 8 * (e + 1) ^ 8 ≤ 2137 ^ 8 * e ^ 8 := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) 8

public theorem three_le_p38Delta_iff {n : ℕ} : 3 ≤ p38Delta n ↔ 256 < n := by
  have := lt_p38Delta_iff (n := n) (d := 2)
  norm_num at this
  omega

public theorem p38Delta_pow_eight_lt_26 {n : ℕ} (h3 : 3 ≤ p38Delta n) :
    p38Delta n ^ 8 < 26 * n := by
  have hn := three_le_p38Delta_iff.mp h3
  have lt := p38Delta_pred_pow_lt (by omega : 1 ≤ n)
  have key := p38_succ_pow_eight_le_three (e := p38Delta n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at key
  generalize p38Delta n ^ 8 = A at key ⊢
  generalize (p38Delta n - 1) ^ 8 = B at key lt
  norm_num at key
  omega

public theorem p38Delta_257 : p38Delta 257 = 3 :=
  p38Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e <;> norm_num⟩

public theorem p38Delta_pow_eight_26_sharp :
    3 ≤ p38Delta 257 ∧ 25 * 257 < p38Delta 257 ^ 8 := by
  rw [p38Delta_257]
  norm_num

public theorem p38Delta_pow_eight_le {n : ℕ} (hn : 4 ≤ n) :
    p38Delta n ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2) := by
  have hℓ : 3 ≤ Nat.clog 2 (n + 2) := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have := (Nat.lt_clog_iff_pow_lt (b := 2) (x := n + 2) (y := 2) (by norm_num)).mpr
      (by omega)
    omega
  have hn24 : 24 * n * 3 ≤ 24 * n * Nat.clog 2 (n + 2) := Nat.mul_le_mul_left _ hℓ
  have h2 : 1 < p38Delta n := lt_p38Delta_iff.mpr (by norm_num; omega)
  rcases Nat.lt_or_ge (p38Delta n) 3 with h3 | h3
  · have e2 : p38Delta n = 2 := by omega
    rw [e2]
    generalize 24 * n * Nat.clog 2 (n + 2) = R at hn24 ⊢
    norm_num
    omega
  · have := p38Delta_pow_eight_lt_26 h3
    generalize 24 * n * Nat.clog 2 (n + 2) = R at hn24 ⊢
    omega

public theorem p38Delta_pow_eight_le_iff {n : ℕ} :
    p38Delta n ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2) ↔ n ≤ 1 ∨ 4 ≤ n := by
  constructor
  · intro hle
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    obtain ⟨h1, h4⟩ := hc
    have e2 : p38Delta n = 2 :=
      p38Delta_eq_iff.mpr ⟨by norm_num; omega,
        fun e he ↦ by interval_cases e <;> norm_num <;> omega⟩
    have hl : Nat.clog 2 (n + 2) ≤ 3 := Nat.clog_le_of_le_pow (by norm_num; omega)
    have hR : 24 * n * Nat.clog 2 (n + 2) ≤ 24 * n * 3 := Nat.mul_le_mul_left _ hl
    rw [e2] at hle
    generalize 24 * n * Nat.clog 2 (n + 2) = R at hR hle
    norm_num at hle
    omega
  · rintro (h | h)
    · interval_cases n
      · rw [p38Delta_zero]; norm_num
      · have e1 : p38Delta 1 = 1 :=
          p38Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e; norm_num⟩
        have : 0 < Nat.clog 2 (1 + 2) := Nat.clog_pos (by norm_num) (by norm_num)
        rw [e1]
        generalize Nat.clog 2 (1 + 2) = L at this ⊢
        norm_num
        omega
    · exact p38Delta_pow_eight_le h

section mainPathBridge
variable {n : ℕ} (h : smallFlag74 n (p38Delta n) = 0)
include h

public theorem p38t_main_pow_eight_lt : 266 * p38Delta n ^ 8 < 267 * n := by
  have d := p38t_main_delta_ge_2137 h
  have lt := p38Delta_pred_pow_lt (by have := p38t_main_two_le h; omega : 1 ≤ n)
  have key := p38_succ_pow_eight_le_2137 (e := p38Delta n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at key
  generalize p38Delta n ^ 8 = A at key ⊢
  generalize (p38Delta n - 1) ^ 8 = B at key lt
  norm_num at key
  omega

public theorem p38t_main_pow_eight_lt_two_mul : p38Delta n ^ 8 < 2 * n := by
  have := p38t_main_pow_eight_lt h
  omega

public theorem p38t_main_pow_eight_le : p38Delta n ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2) := by
  have := p38t_main_n_gt_pow h
  exact p38Delta_pow_eight_le (by have : (4 : ℕ) ≤ 24 ^ 8 := by norm_num
                                  omega)

public theorem p38t_main_not_pow_nine_le : 24 * n * Nat.clog 2 (n + 2) < p38Delta n ^ 9 := by
  have hl := p38t_main_clog_lt h
  have hn := p38t_main_pos h
  have hle := le_p38Delta_pow n
  calc 24 * n * Nat.clog 2 (n + 2) = 24 * Nat.clog 2 (n + 2) * n := by ring
    _ < p38Delta n * n := Nat.mul_lt_mul_of_pos_right hl hn
    _ ≤ p38Delta n * p38Delta n ^ 8 := Nat.mul_le_mul_left _ hle
    _ = p38Delta n ^ 9 := by ring

end mainPathBridge

public theorem p38Delta_2136_pow : p38Delta (2136 ^ 8) = 2136 :=
  le_antisymm (p38Delta_le_iff.mpr le_rfl)
    (Nat.succ_le_of_lt (lt_p38Delta_iff.mpr (by norm_num)))

public theorem p38Delta_2136_pow_succ : p38Delta (2136 ^ 8 + 1) = 2137 :=
  le_antisymm (p38Delta_le_iff.mpr (by norm_num))
    (Nat.succ_le_of_lt (lt_p38Delta_iff.mpr (by norm_num)))

private theorem clog_2136_pow : Nat.clog 2 (2136 ^ 8 + 2) = 89 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
  exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num))

public theorem p38t_smallFlag_2136_pow : smallFlag74 (2136 ^ 8) (p38Delta (2136 ^ 8)) = 1 := by
  rw [smallFlag74_eq_le, p38Delta_2136_pow, clog_2136_pow]
  decide

public theorem p38t_smallFlag_2136_pow_succ :
    smallFlag74 (2136 ^ 8 + 1) (p38Delta (2136 ^ 8 + 1)) = 0 :=
  p38t_main_iff.mpr (by omega)

public theorem p38t_main_pow_eight_sharp :
    smallFlag74 (2136 ^ 8 + 1) (p38Delta (2136 ^ 8 + 1)) = 0 ∧
      268 * (2136 ^ 8 + 1) ≤ 267 * p38Delta (2136 ^ 8 + 1) ^ 8 := by
  refine ⟨p38t_smallFlag_2136_pow_succ, ?_⟩
  rw [p38Delta_2136_pow_succ]
  norm_num

public theorem p38Delta_pow_eight_le_self_iff {n : ℕ} :
    p38Delta n ^ 8 ≤ n ↔ p38Delta n ^ 8 = n :=
  ⟨fun hle ↦ le_antisymm hle (le_p38Delta_pow n), fun he ↦ he.le⟩

public theorem p38Delta_two_pow_120 : p38Delta (2 ^ 120) = 32768 :=
  le_antisymm (p38Delta_le_iff.mpr (by norm_num))
    (Nat.succ_le_of_lt (lt_p38Delta_iff.mpr (by norm_num)))

public theorem p38Delta_two_pow_120_pow_eq : p38Delta (2 ^ 120) ^ 8 = 2 ^ 120 := by
  rw [p38Delta_two_pow_120]; norm_num

public theorem p38Delta_two_pow_120_succ : p38Delta (2 ^ 120 + 1) = 32769 :=
  le_antisymm (p38Delta_le_iff.mpr (by norm_num))
    (Nat.succ_le_of_lt (lt_p38Delta_iff.mpr (by norm_num)))

public theorem p38t_main_not_pow_eight_le_self :
    smallFlag74 (2 ^ 120 + 1) (p38Delta (2 ^ 120 + 1)) = 0 ∧
      ¬ p38Delta (2 ^ 120 + 1) ^ 8 ≤ 2 ^ 120 + 1 := by
  refine ⟨p38t_smallFlag_of_threshold (by unfold p38tN0; omega), ?_⟩
  rw [p38Delta_two_pow_120_succ]
  norm_num

public theorem p38t_old_premise_fails_two_pow_120 :
    smallFlag74 (2 ^ 120) (p38Delta (2 ^ 120)) = 0 ∧
      24 * 2 ^ 120 * Nat.clog 2 (2 ^ 120 + 2) < p38Delta (2 ^ 120) ^ 9 :=
  ⟨p38t_smallFlag_of_threshold le_rfl,
    p38t_main_not_pow_nine_le (p38t_smallFlag_of_threshold le_rfl)⟩

end Bridge

section Patch

public structure SetupDir38 {w : ℕ} (m : Mem w) (n : ℕ) : Prop where
  dir : Dir74 m n (p38Delta n)
  width : Holds m dir74Width (wordWidth 96 n)
  rho : Holds m dir74Rho (p38Rho n)
  A : Holds m dir74A (p38A n)
  bits : Holds m dir74Bits ((5 * p38Delta n + 1) * (73 * n))
  small : Holds m dir74Small (smallFlag74 n (p38Delta n))

public theorem SetupDir38.rho_sq {w n : ℕ} {m : Mem w} (s : SetupDir38 m n)
    (main : smallFlag74 n (p38Delta n) = 0) :
    Holds m dir74Rho (p38Delta n ^ 2) ∧ Holds m dir74A (p38Delta n ^ 2) := by
  have e := p38t_main_rho_eq main
  refine ⟨?_, ?_⟩
  · rw [← e]; exact s.rho
  · rw [← e]; exact s.A

public theorem SetupDir38.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir38 m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir38 m' n := by
  have rd : ∀ {a v : ℕ}, Holds m a v → 192 ≤ a → a < 256 → Holds m' a v := fun hv la ua ↦
    Holds.of_same hv s (by unfold cstackBase at fits; omega) (by unfold low74Dir; omega)
      (by unfold cstackBase; omega)
  exact ⟨h.dir.of_same s fits, rd h.width (by decide) (by decide),
    rd h.rho (by decide) (by decide), rd h.A (by decide) (by decide),
    rd h.bits (by decide) (by decide), rd h.small (by decide) (by decide)⟩

private theorem p38_holds_of_eq {w a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (e : m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) : Holds m' a v :=
  e.trans h

local macro "p38_omega" : tactic => `(tactic| first
  | omega
  | ((simp only [dir74Relocated, dir74N, dir74Clog, dir74Seg, dir74Delta, dir74Width, dir74Rho,
      dir74A, dir74Bits, dir74Small, dir74E, cstackBase] at *) <;> omega))

@[expose] public def pr38Patch (C : ℕ) : Stmt :=
  .seq (p38DeltaProgram C) (.seq (setup74Bits C) (smallFlag74Program C))

@[expose] public def pr38PatchSteps (n : ℕ) : ℕ := 52 * p38Delta n + 128

public theorem pr38PatchSteps_le (n : ℕ) : pr38PatchSteps n ≤ 52 * n + 128 := by
  have := p38Delta_le_self n
  unfold pr38PatchSteps
  omega

public theorem pr38Patch_spec_gen {n C Δ : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (dir : Dir74 m n Δ) (width : Holds m dir74Width (wordWidth 96 n)) :
    MemSpec (pr38Patch C) m fun k m' ↦
      SetupDir38 m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr38PatchSteps n := by
  obtain ⟨cells, -, -, lFit⟩ := setup74_word_fits n
  have dFit := p38Delta_lt_word n
  obtain ⟨dn, dc, ds, -, db⟩ := dir
  have nCell : Holds m dir74N n := dn
  unfold pr38Patch pr38PatchSteps
  refine MemSpec.bind (p38DeltaProgram_spec_word ctrl nCell) ?_
  rintro k₁ m₁ ⟨d196, r198, a199, F₁, hk₁⟩
  have n₁ : Holds m₁ dir74N n := p38_holds_of_eq nCell
    (F₁ dir74N (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega))
  refine MemSpec.bind (setup74Bits_spec ctrl cells n₁ d196) ?_
  rintro k₂ m₂ ⟨b200, F₂, rfl⟩
  have F₂₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta →
      i ≠ dir74Rho → i ≠ dir74A → i ≠ dir74Bits →
      m₂ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i hi hC h1 h2 h3 h4 ↦ (F₂ i hi hC h4).trans (F₁ i hi hC h1 h2 h3)
  have l₂ : Holds m₂ dir74Clog (Nat.clog 2 (n + 2)) := p38_holds_of_eq (v := _) dc
    (F₂₁ dir74Clog (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega))
  have d₂ : Holds m₂ dir74Delta (p38Delta n) :=
    p38_holds_of_eq d196 (F₂ dir74Delta (by p38_omega) (by p38_omega) (by p38_omega))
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
  · exact p38_holds_of_eq nCell (G dir74N (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega))
  · exact p38_holds_of_eq (v := Nat.clog 2 (n + 2)) dc (G dir74Clog (by p38_omega)
      (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega))
  · exact p38_holds_of_eq (v := seg n) ds (G dir74Seg (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega))
  · exact p38_holds_of_eq d196 (G₁ dir74Delta (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega))
  · have := r.index_lt
    unfold region74Count at this
    refine p38_holds_of_eq (a := dir74Base r) (v := regionBase n r) (db r) ?_
    unfold dir74Base
    exact G _ (by omega) (by omega) (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega)
  · exact p38_holds_of_eq width (G dir74Width (by p38_omega) (by p38_omega)
      (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega) (by p38_omega))
  · exact p38_holds_of_eq r198 (G₁ dir74Rho (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega))
  · exact p38_holds_of_eq a199 (G₁ dir74A (by p38_omega) (by p38_omega) (by p38_omega)
      (by p38_omega))
  · exact p38_holds_of_eq b200 (G₂ dir74Bits (by p38_omega) (by p38_omega) (by p38_omega))

public theorem pr38Frame_same_low {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 0 C m m' :=
  fun i fi _ ui ↦ f i fi (Or.inl ui) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem pr38Frame_same_head {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 192 196 m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem pr38Frame_same_width {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same dir74Width (dir74Width + 1) m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by p38_omega)) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem pr38Frame_same_mid {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 201 209 m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem pr38Frame_same_hi {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') : Same 210 cstackBase m m' :=
  fun i fi li ui ↦ f i fi (Or.inr (by omega)) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem pr38Frame_same_above {w C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (f : Pr31PatchFrame C m m') (top : ℕ) : Same cstackBase top m m' :=
  fun i fi li _ ↦ f i fi (Or.inr (by p38_omega)) (by p38_omega) (by p38_omega) (by p38_omega)
    (by p38_omega) (by p38_omega)

public theorem dir31Extra_of_pr38Frame {w n C : ℕ} {m m' : Mem w} (ctrl : C + 8 ≤ 192)
    (d : Dir31Extra m n) (f : Pr31PatchFrame C m m') (fits : 221 ≤ 2 ^ w) :
    Dir31Extra m' n :=
  d.of_same (pr38Frame_same_hi ctrl f) (by norm_num) (by unfold cstackBase; norm_num) fits

public theorem pr38Patch_spec {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir31 m n) :
    MemSpec (pr38Patch C) m fun k m' ↦
      SetupDir38 m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr38PatchSteps n :=
  pr38Patch_spec_gen ctrl setup.dir setup.width

public theorem pr38Patch_spec_X {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir31X m n) :
    MemSpec (pr38Patch C) m fun k m' ↦
      SetupDir38 m' n ∧ Dir31Extra m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr38PatchSteps n := by
  have fits : 221 ≤ 2 ^ wordWidth 96 n := by
    have := delta74_cells_fit n
    omega
  refine MemSpec.mono (pr38Patch_spec ctrl setup.toSetupDir31) ?_
  rintro k m' ⟨s, f, hk⟩
  exact ⟨s, dir31Extra_of_pr38Frame ctrl setup.extra f fits, f, hk⟩

end Patch

section Regression

public theorem p37Delta_257 : p37Delta 257 = 2 :=
  p37Delta_eq_iff.mpr ⟨by norm_num, fun e he ↦ by interval_cases e <;> norm_num⟩

public theorem p37Delta_ne_p38Delta_257 : p37Delta 257 ≠ p38Delta 257 := by
  rw [p37Delta_257, p38Delta_257]; decide

public theorem p37Delta_eq_p38Delta_of_le {n : ℕ} (hn : n ≤ 256) : p37Delta n = p38Delta n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [p37Delta_zero, p38Delta_zero]
    · rw [(p37Delta_eq_iff (d := 1)).mpr ⟨by norm_num, fun e he ↦ by interval_cases e; norm_num⟩,
        (p38Delta_eq_iff (d := 1)).mpr ⟨by norm_num, fun e he ↦ by interval_cases e; norm_num⟩]
  · rw [(p37Delta_eq_iff (d := 2)).mpr ⟨by norm_num; omega,
        fun e he ↦ by interval_cases e <;> norm_num <;> omega⟩,
      (p38Delta_eq_iff (d := 2)).mpr ⟨by norm_num; omega,
        fun e he ↦ by interval_cases e <;> norm_num <;> omega⟩]

public theorem setupDir37_not_setupDir38_257 {m : Mem (wordWidth 96 257)} :
    ¬ (SetupDir37 m 257 ∧ SetupDir38 m 257) := by
  rintro ⟨h37, h38⟩
  have a := h37.dir.2.2.2.1
  have b := h38.dir.2.2.2.1
  rw [p37Delta_257] at a
  rw [p38Delta_257, a] at b
  have e := congrArg BitVec.toNat (Value.word.inj (Option.some.inj b))
  have hp : 256 ≤ 2 ^ wordWidth 96 257 := delta74_cells_fit 257
  simp only [BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

public theorem p37Delta_lt_p38Delta_two_pow_120 :
    p37Delta (2 ^ 120) = 10322 ∧ p38Delta (2 ^ 120) = 32768 :=
  ⟨p37Delta_two_pow_120, p38Delta_two_pow_120⟩

public theorem flag_mismatch_2136_pow_succ :
    smallFlag74 (2136 ^ 8 + 1) (p38Delta (2136 ^ 8 + 1)) = 0 ∧
      smallFlag74 (2136 ^ 8 + 1) (p37Delta (2136 ^ 8 + 1)) = 1 := by
  refine ⟨p38t_smallFlag_2136_pow_succ, ?_⟩
  have hd : p37Delta (2136 ^ 8 + 1) ≤ 1024 := p37Delta_le_iff.mpr (by norm_num)
  have hℓ : 88 < Nat.clog 2 (2136 ^ 8 + 1 + 2) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num)
  rw [smallFlag74_eq_le, ite_eq_left_iff]
  omega

public theorem flag_mismatch_2448_pow :
    smallFlag74 (2448 ^ 9) (p38Delta (2448 ^ 9)) = 0 ∧
      smallFlag74 (2448 ^ 9) (p37Delta (2448 ^ 9)) = 1 :=
  ⟨p38t_main_iff.mpr (by norm_num), p37t_smallFlag_2448_pow⟩

end Regression

section PrefixDefs

open UDG UDG.Spec

public structure SetupDir38X {w : ℕ} (m : Mem w) (n : ℕ) : Prop extends SetupDir38 m n where
  extra : Dir31Extra m n

public theorem SetupDir38X.of_same {w n : ℕ} {m m' : Mem w} (h : SetupDir38X m n)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : SetupDir38X m' n :=
  ⟨h.toSetupDir38.of_same s fits,
    h.extra.of_same s (by unfold low74Dir; omega) (by unfold cstackBase; omega)
      (by unfold cstackBase at fits; omega)⟩

public theorem pr38Patch_spec_X' {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir31X m n) :
    MemSpec (pr38Patch C) m fun k m' ↦
      SetupDir38X m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ pr38PatchSteps n :=
  MemSpec.mono (pr38Patch_spec_X ctrl setup) fun _ _ ⟨s, x, f, hk⟩ ↦ ⟨⟨s, x⟩, f, hk⟩

@[expose, reducible] public noncomputable def main38Ctx {n : ℕ} (point : Input n)
    (L : StaticData74 n) : Section74Context n :=
  Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p38Delta n)

end PrefixDefs

end BeyondImp038Param

#print axioms BeyondImp038Param.p38_exists
#print axioms BeyondImp038Param.p38Delta_le_iff
#print axioms BeyondImp038Param.le_p38Delta_pow
#print axioms BeyondImp038Param.lt_p38Delta_iff
#print axioms BeyondImp038Param.p38Delta_eq_iff
#print axioms BeyondImp038Param.p38Delta_zero
#print axioms BeyondImp038Param.p38Delta_pos
#print axioms BeyondImp038Param.p38Delta_pred_pow_lt
#print axioms BeyondImp038Param.p38Delta_le_self
#print axioms BeyondImp038Param.p38Delta_mono
#print axioms BeyondImp038Param.p38Delta_eq_nthRoot
#print axioms BeyondImp038Param.p38Delta_pow_le
#print axioms BeyondImp038Param.p38Rho_le_self
#print axioms BeyondImp038Param.p38Rho_le_sq
#print axioms BeyondImp038Param.p38Rho_pos
#print axioms BeyondImp038Param.p37Delta_le_p38Delta
#print axioms BeyondImp038Param.p37Rho_le_p38Rho
#print axioms BeyondImp038Param.p31Delta_le_p38Delta
#print axioms BeyondImp038Param.p31Rho_le_p38Rho
#print axioms BeyondImp038Param.p38_Y_pow
#print axioms BeyondImp038Param.p38_Y_nonneg
#print axioms BeyondImp038Param.p38_one_le_Y
#print axioms BeyondImp038Param.p38_Y_le_iff
#print axioms BeyondImp038Param.p38Delta_ge_Y
#print axioms BeyondImp038Param.p38Delta_eq_ceil
#print axioms BeyondImp038Param.p38Delta_lt_Y_add_one
#print axioms BeyondImp038Param.p38Delta_le_two_Y
#print axioms BeyondImp038Param.p38Rho_ge_Ysq
#print axioms BeyondImp038Param.p38Rho_le_four_Ysq
#print axioms BeyondImp038Param.p38_Y_pow15
#print axioms BeyondImp038Param.p38Delta_word_fit
#print axioms BeyondImp038Param.p38DeltaTest_spec
#print axioms BeyondImp038Param.p38DeltaProgram_spec
#print axioms BeyondImp038Param.p38DeltaProgram_spec_word
#print axioms BeyondImp038Param.p38tN0_eq_p37tN0
#print axioms BeyondImp038Param.p38tN0_le_p31tN0
#print axioms BeyondImp038Param.p38t_threshold
#print axioms BeyondImp038Param.p38t_threshold_p31tN0
#print axioms BeyondImp038Param.p38t_exists_threshold
#print axioms BeyondImp038Param.p38t_smallFlag_of_threshold
#print axioms BeyondImp038Param.p38t_main_of_p31_main
#print axioms BeyondImp038Param.p38t_main_of_p37_main
#print axioms BeyondImp038Param.p38t_smallFlag_zero
#print axioms BeyondImp038Param.p38t_smallFlag_one
#print axioms BeyondImp038Param.p38t_main_clog_lt
#print axioms BeyondImp038Param.p38t_main_clog_le
#print axioms BeyondImp038Param.p38t_main_delta_ge
#print axioms BeyondImp038Param.p38t_main_n_gt_pow
#print axioms BeyondImp038Param.p38t_main_two_le
#print axioms BeyondImp038Param.p38t_main_pos
#print axioms BeyondImp038Param.p38t_main_sq_le
#print axioms BeyondImp038Param.p38t_main_rho_eq
#print axioms BeyondImp038Param.p38t_main_rho_pos
#print axioms BeyondImp038Param.p38t_main_four_delta_succ_le
#print axioms BeyondImp038Param.p38t_main_sampler_pos_le
#print axioms BeyondImp038Param.p38t_main_delta_ge_505
#print axioms BeyondImp038Param.p38t_main_delta_ge_2137
#print axioms BeyondImp038Param.p38t_main_n_gt_2136_pow
#print axioms BeyondImp038Param.p38t_threshold_exact
#print axioms BeyondImp038Param.p38t_main_iff
#print axioms BeyondImp038Param.p38t_2136_pow_lt_p38tN0
#print axioms BeyondImp038Param.p38t_bits_le_seg
#print axioms BeyondImp038Param.p38Delta_lt_word
#print axioms BeyondImp038Param.p38t_smallFlagProgram_spec_word
#print axioms BeyondImp038Param.p38t_smallFlagProgram_spec_main
#print axioms BeyondImp038Param.p38t_smallFlagProgram_spec_zero
#print axioms BeyondImp038Param.three_le_p38Delta_iff
#print axioms BeyondImp038Param.p38Delta_pow_eight_lt_26
#print axioms BeyondImp038Param.p38Delta_257
#print axioms BeyondImp038Param.p38Delta_pow_eight_26_sharp
#print axioms BeyondImp038Param.p38Delta_pow_eight_le
#print axioms BeyondImp038Param.p38Delta_pow_eight_le_iff
#print axioms BeyondImp038Param.p38t_main_pow_eight_lt
#print axioms BeyondImp038Param.p38t_main_pow_eight_lt_two_mul
#print axioms BeyondImp038Param.p38t_main_pow_eight_le
#print axioms BeyondImp038Param.p38t_main_not_pow_nine_le
#print axioms BeyondImp038Param.p38Delta_2136_pow
#print axioms BeyondImp038Param.p38Delta_2136_pow_succ
#print axioms BeyondImp038Param.p38t_smallFlag_2136_pow
#print axioms BeyondImp038Param.p38t_smallFlag_2136_pow_succ
#print axioms BeyondImp038Param.p38t_main_pow_eight_sharp
#print axioms BeyondImp038Param.p38Delta_pow_eight_le_self_iff
#print axioms BeyondImp038Param.p38Delta_two_pow_120
#print axioms BeyondImp038Param.p38Delta_two_pow_120_pow_eq
#print axioms BeyondImp038Param.p38Delta_two_pow_120_succ
#print axioms BeyondImp038Param.p38t_main_not_pow_eight_le_self
#print axioms BeyondImp038Param.p38t_old_premise_fails_two_pow_120
#print axioms BeyondImp038Param.SetupDir38
#print axioms BeyondImp038Param.SetupDir38.rho_sq
#print axioms BeyondImp038Param.SetupDir38.of_same
#print axioms BeyondImp038Param.pr38PatchSteps_le
#print axioms BeyondImp038Param.pr38Patch_spec_gen
#print axioms BeyondImp038Param.pr38Frame_same_low
#print axioms BeyondImp038Param.pr38Frame_same_head
#print axioms BeyondImp038Param.pr38Frame_same_width
#print axioms BeyondImp038Param.pr38Frame_same_mid
#print axioms BeyondImp038Param.pr38Frame_same_hi
#print axioms BeyondImp038Param.pr38Frame_same_above
#print axioms BeyondImp038Param.dir31Extra_of_pr38Frame
#print axioms BeyondImp038Param.pr38Patch_spec
#print axioms BeyondImp038Param.pr38Patch_spec_X
#print axioms BeyondImp038Param.p37Delta_257
#print axioms BeyondImp038Param.p37Delta_ne_p38Delta_257
#print axioms BeyondImp038Param.p37Delta_eq_p38Delta_of_le
#print axioms BeyondImp038Param.setupDir37_not_setupDir38_257
#print axioms BeyondImp038Param.p37Delta_lt_p38Delta_two_pow_120
#print axioms BeyondImp038Param.flag_mismatch_2136_pow_succ
#print axioms BeyondImp038Param.flag_mismatch_2448_pow
#print axioms BeyondImp038Param.SetupDir38X
#print axioms BeyondImp038Param.SetupDir38X.of_same
#print axioms BeyondImp038Param.pr38Patch_spec_X'
