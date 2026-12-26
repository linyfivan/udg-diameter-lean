module

public import Main74PrefixAudit
public import Imp12Param31Audit

namespace ImproveAudit

open BaselineAudit UDG.Ram

section mainPath
variable {n : ℕ} (h : smallFlag74 n (p31Delta n) = 0)
include h

public theorem pr31_main_clog_lt : 24 * Nat.clog 2 (n + 2) < p31Delta n :=
  smallFlag74_eq_zero_iff.mp h

public theorem pr31_main_delta_ge : 25 ≤ p31Delta n := by
  have := pr31_main_clog_lt h
  have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

public theorem pr31_main_n_gt_pow : 24 ^ 16 < n := by
  have d := pr31_main_delta_ge h
  have n1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [p31Delta_zero] at d; omega
    · exact h0
  have lt := p31Delta_pred_pow_lt n1
  have : 24 ^ 16 ≤ (p31Delta n - 1) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  omega

public theorem pr31_main_two_le : 2 ≤ n := by
  have := pr31_main_n_gt_pow h
  have : (2 : ℕ) ≤ 24 ^ 16 := by norm_num
  omega

public theorem pr31_main_sq_le : p31Delta n ^ 2 ≤ n := by
  have d := pr31_main_delta_ge h
  have lt := p31Delta_pred_pow_lt (by have := pr31_main_two_le h; omega : 1 ≤ n)
  obtain ⟨e, he⟩ : ∃ e, e = p31Delta n - 1 := ⟨_, rfl⟩
  have hΔ : p31Delta n = e + 1 := by omega
  rw [← he] at lt
  rw [hΔ]
  have e24 : 24 ≤ e := by omega
  have h3 : (e + 1) ^ 2 ≤ e ^ 3 := by nlinarith
  have h16 : e ^ 3 ≤ e ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

public theorem pr31_main_rho_eq : p31Rho n = p31Delta n ^ 2 :=
  min_eq_right (pr31_main_sq_le h)

end mainPath

public structure SetupDir31 {w : ℕ} (m : Mem w) (n : ℕ) : Prop where
  dir : Dir74 m n (p31Delta n)
  width : Holds m dir74Width (wordWidth 96 n)
  rho : Holds m dir74Rho (p31Rho n)
  A : Holds m dir74A (p31A n)
  bits : Holds m dir74Bits ((5 * p31Delta n + 1) * (73 * n))
  small : Holds m dir74Small (smallFlag74 n (p31Delta n))

public theorem SetupDir31.rho_sq {w n : ℕ} {m : Mem w} (s : SetupDir31 m n)
    (main : smallFlag74 n (p31Delta n) = 0) :
    Holds m dir74Rho (p31Delta n ^ 2) ∧ Holds m dir74A (p31Delta n ^ 2) := by
  have e := pr31_main_rho_eq main
  refine ⟨?_, ?_⟩
  · rw [← e]; exact s.rho
  · rw [← e]; exact s.A

private theorem pr31_holds_of_eq {w a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (e : m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) : Holds m' a v :=
  e.trans h

local macro "pr31_omega" : tactic => `(tactic| first
  | omega
  | ((simp only [dir74Relocated, dir74N, dir74Clog, dir74Seg, dir74Delta, dir74Width, dir74Rho,
      dir74A, dir74Bits, dir74Small, dir74E, cstackBase] at *) <;> omega))

@[expose] public def pr31Patch (C : ℕ) : Stmt :=
  .seq (p31DeltaProgram C) (.seq (setup74Bits C) (smallFlag74Program C))

@[expose] public def Pr31PatchFrame {w : ℕ} (C : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta → i ≠ dir74Rho → i ≠ dir74A →
    i ≠ dir74Bits → i ≠ dir74Small → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem pr31Patch_spec {n C : ℕ} {m : Mem (wordWidth 96 n)} (ctrl : C + 8 ≤ 192)
    (setup : SetupDir74 m n) :
    MemSpec (pr31Patch C) m fun k m' ↦
      SetupDir31 m' n ∧ Pr31PatchFrame C m m' ∧ k ≤ 45 * p31Delta n + 121 := by
  obtain ⟨cells, -, -, lFit⟩ := setup74_word_fits n
  have dFit : p31Delta n < 2 ^ wordWidth 96 n := by
    have := p31Delta_le_self n
    have := low_le_seg n
    have := seg_lt n
    omega
  obtain ⟨dn, dc, ds, -, db⟩ := setup.dir
  have nCell : Holds m dir74N n := dn
  unfold pr31Patch
  refine MemSpec.bind (p31DeltaProgram_spec_word ctrl nCell) ?_
  rintro k₁ m₁ ⟨d196, r198, a199, F₁, hk₁⟩
  have n₁ : Holds m₁ dir74N n := pr31_holds_of_eq nCell
    (F₁ dir74N (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega))
  refine MemSpec.bind (setup74Bits_spec ctrl cells n₁ d196) ?_
  rintro k₂ m₂ ⟨b200, F₂, rfl⟩
  have F₂₁ : ∀ i, i < 2 ^ wordWidth 96 n → (i < C ∨ C + 8 ≤ i) → i ≠ dir74Delta →
      i ≠ dir74Rho → i ≠ dir74A → i ≠ dir74Bits →
      m₂ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i hi hC h1 h2 h3 h4 ↦ (F₂ i hi hC h4).trans (F₁ i hi hC h1 h2 h3)
  have l₂ : Holds m₂ dir74Clog (Nat.clog 2 (n + 2)) := pr31_holds_of_eq (v := _) dc
    (F₂₁ dir74Clog (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega))
  have d₂ : Holds m₂ dir74Delta (p31Delta n) :=
    pr31_holds_of_eq d196 (F₂ dir74Delta (by pr31_omega) (by pr31_omega) (by pr31_omega))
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
  · exact pr31_holds_of_eq nCell (G dir74N (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega))
  · exact pr31_holds_of_eq (v := Nat.clog 2 (n + 2)) dc (G dir74Clog (by pr31_omega)
      (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega))
  · exact pr31_holds_of_eq (v := seg n) ds (G dir74Seg (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega))
  · exact pr31_holds_of_eq d196 (G₁ dir74Delta (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega))
  · have := r.index_lt
    unfold region74Count at this
    refine pr31_holds_of_eq (a := dir74Base r) (v := regionBase n r) (db r) ?_
    unfold dir74Base
    exact G _ (by omega) (by omega) (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega)
  · exact pr31_holds_of_eq setup.width (G dir74Width (by pr31_omega) (by pr31_omega)
      (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega) (by pr31_omega))
  · exact pr31_holds_of_eq r198 (G₁ dir74Rho (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega))
  · exact pr31_holds_of_eq a199 (G₁ dir74A (by pr31_omega) (by pr31_omega) (by pr31_omega)
      (by pr31_omega))
  · exact pr31_holds_of_eq b200 (G₂ dir74Bits (by pr31_omega) (by pr31_omega) (by pr31_omega))

public theorem SetupDir31.of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir31 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir31 m' n := by
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, -⟩ := p74_layout n
  have off : ∀ a, 192 ≤ a → a < 256 → (a < 201 ∨ 208 ≤ a) → ¬ Produce74Frame n a := by
    intro a h1 h2 h3
    unfold Produce74Frame
    omega
  have rd : ∀ a v, 192 ≤ a → a < 256 → (a < 201 ∨ 208 ≤ a) → Holds m a v → Holds m' a v :=
    fun a v h1 h2 h3 hv ↦ ldHolds_of_frame f hv (by omega) (off a h1 h2 h3)
  exact ⟨tbDir74_of_frame h.dir f (by omega) fun i hi ↦ off i (by omega) (by omega) (by omega),
    rd _ _ (by decide) (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) (by decide) h.rho,
    rd _ _ (by decide) (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) (by decide) h.bits,
    rd _ _ (by decide) (by decide) (by decide) h.small⟩

public theorem produce74Front_spec_dir {n Δ : ℕ} (point : UDG.Spec.Input n)
    {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m) (hn : 0 < n)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74Front m fun k m' ↦
      (∀ v : Fin n, Holds m' (regionBase n .staticData + stVec n 0 + v)
        (pointKind (fun v ↦ halfCoordinates (point v)) v)) ∧
      BfsReady74 (fun v ↦ halfCoordinates (point v)) m' ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ bfsSteps74 bs74CB n + 87 * n + 74 + 63 * (n + 1) := by
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, h44⟩ := p74_layout n
  have off : ∀ i, (192 ≤ i ∧ i < 197) ∨ (224 ≤ i ∧ i < 256) → ¬ Produce74Frame n i := by
    intro i hi
    unfold Produce74Frame
    omega
  unfold produce74Front
  refine MemSpec.bind (total74_ofInput_connected_spec bfs74_seeds hn point 0 Δ
    dir input ready conn) ?_
  rintro k₁ m₁ ⟨-, ready₁, f₁, c₁⟩
  have ready₁' : BfsReady74 (fun v ↦ halfCoordinates (point v)) m₁ := ready₁
  have f₁' : FrameOn (Produce74Frame n) m m₁ := f₁.mono (totalFrame74_sub n)
  have dir₁ : Dir74 m₁ n Δ := tbDir74_of_frame dir f₁' (by omega) off
  have input₁ := input.of_produceFrame f₁'
  refine MemSpec.mono (geomKind74_spec_word (C := 128) (by norm_num) dir₁ input₁) ?_
  rintro k₂ m₂ ⟨kinds, f₂, c₂⟩
  have f₂' := f₂.frameOn
  have ready₂ : BfsReady74 (fun v ↦ halfCoordinates (point v)) m₂ := by
    refine ready₁'.of_same (f₂'.same fun a h1 h2 ↦ ?_)
    unfold bfsPrivate74 at h1
    unfold stVec
    omega
  exact ⟨kinds, ready₂, f₁'.trans (f₂'.mono (kindFrame_sub n)), by omega⟩

@[expose] public def produceSteps31 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p31Delta n)

public theorem produce74_spec31 {n : ℕ} (point : UDG.Spec.Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p31Delta n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p31Delta n)) L ∧
      BfsReady74 (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (p31Delta n)).point m' ∧
      L.B * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps31 n := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := by have := pr31_main_two_le main; omega
  have hΔ := (pr31_main_clog_lt main).le
  have hΔn := p31Delta_le_self n
  have hΔpos : 0 < p31Delta n := by have := pr31_main_delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (p31Delta n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec_dir point setup.dir input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setup.of_produceFrame f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (p31Delta n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setup₁.of_produceFrame f₂
  obtain ⟨rho₂, A₂⟩ := setup₂.rho_sq main
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p31Delta n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (p31Delta n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (p31Delta n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p31Delta n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    rho₂ A₂ setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceSteps31
  unfold produceBound74 at mono ⊢
  omega

public theorem pr31_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p31Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) ≤ 2 * (p31Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p31Delta n) ^ 16 := by
    have h1 := le_p31Delta_pow n
    have h2 : 1 ≤ p31Delta n ^ 16 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p31Delta n : ℝ)) ^ (16 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p31Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 16)
      ≤ ((2 * (p31Delta n : ℝ)) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p31Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pr31_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p31Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p31Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p31Delta n * p31Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * (p31Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pr31_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * (2 * (p31Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * (p31Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem produceSteps31_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (produceSteps31 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  refine ⟨140000 * C + 254604 * 48 * C ^ 2, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p31Delta n)
  have hreal : (produceSteps31 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps31
    exact_mod_cast hnat
  have hBy := pr31_bdCount_rpow_le n
  have hexp : ((n : ℝ) + 1) ^ (1 + ε / 2) ≤ ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hsq : (bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
    have m1 := mul_le_mul hP hP P0 (by positivity)
    calc _ ≤ (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) * (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) := m1
      _ = C ^ 2 * (((n : ℝ) + 1) ^ (1 + ε / 2) * ((n : ℝ) + 1) ^ (1 + ε / 2)) := by ring
      _ = C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
          rw [← Real.rpow_add x0]
          congr 2
          ring
  have hsplit : ((n : ℝ) + 1) ^ (2 + ε) =
      ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 16) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  have hBP : ((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      48 * C ^ 2 * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by
    refine le_of_mul_le_mul_right ?_ y0
    calc _ = (((24 * n * Nat.clog 2 (n + 2) / p31Delta n : ℕ) : ℝ) *
            ((n : ℝ) + 1) ^ ((1 : ℝ) / 16)) * (bfsSteps74 1 n : ℝ) := by ring
      _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
          mul_le_mul_of_nonneg_right hBy P0
      _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
      _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by rw [hsplit]; ring
  have hlin : 140000 * (bfsSteps74 1 n : ℝ) ≤
      140000 * (C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε)) := by
    have := hP.trans (mul_le_mul_of_nonneg_left hexp C0)
    linarith
  calc (produceSteps31 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε)) +
        254604 * (48 * C ^ 2 * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε)) := by linarith
    _ = (140000 * C + 254604 * 48 * C ^ 2) * ((n : ℝ) + 1) ^ ((31 : ℝ) / 16 + ε) := by ring

@[expose, reducible] public noncomputable def pr31Ctx {n : ℕ} (point : UDG.Spec.Input n)
    (L : StaticData74 n) : Section74Context n :=
  Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (p31Delta n)

@[expose] public def pr31SmallSteps (n : ℕ) : ℕ :=
  10000 * (2 * p31Delta n ^ 4 * n +
    24 * n * Nat.clog 2 (n + 2) / p31Delta n * n * Nat.clog 2 (n + 2) +
    625 * p31Delta n ^ 14 * n) + 64 * n + 115

public structure Pr31MainAt {n : ℕ} (point : UDG.Spec.Input n)
    (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n) : Prop where
  main : smallFlag74 n (p31Delta n) = 0
  conn : (UDG.Spec.unitDiskGraph point).Connected
  bern : BernFamilyState σ0 n ((pr31Ctx point L).Δ ^ 2) low74Sampler (regionBase n .table)
    (table74Len (pr31Ctx point L))
  static : Static74 σ0.memory (pr31Ctx point L) L
  ready : BfsReady74 (pr31Ctx point L).point σ0.memory
  answer : Holds σ0.memory dir74Ans
    (max (pr31Ctx point L).E (L.smallEccMax (pr31Ctx point L).graph (pr31Ctx point L).Δ))
  boundary : L.B * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2)

public theorem pr31Body_run {n : ℕ} (point : UDG.Spec.Input n) {m : Mem (wordWidth 96 n)}
    {σ : Store (wordWidth 96 n)} (hσ : σ.memory = m) (setup : SetupDir31 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p31Delta n) = 0) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape main74Body σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    (∃ k σ0 L, Exec tape main74Body σ c k (.normal σ0 c) ∧ Pr31MainAt point σ0 L ∧
        k ≤ produceSteps31 n + pr31SmallSteps n + 16) := by
  have hn : 0 < n := by have := pr31_main_two_le main; omega
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    have fit := static74_fits n
    have low := low_le_seg n
    obtain ⟨-, -, -, bB, -⟩ := static74_bases n
    obtain ⟨k5, σ5, e5, L, static5, ready5, hB, -, hk5⟩ :=
      produce74_spec31 point setup input ready main conn tape c σ hσ
    have static5' : Static74 σ5.memory (pr31Ctx point L) L := static5
    obtain ⟨σ6, e6, m6⟩ := copyWordCell_exec (src := dir74E) (dst := dir74Ans) (tape := tape)
      (cursor := c) (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5'.dirs.E
    have static6 : Static74 σ6.memory (pr31Ctx point L) L := by
      rw [m6]; exact static5'.cellUpdate_ans (by omega) _
    have ready6 : BfsReady74 (pr31Ctx point L).point σ6.memory := by
      rw [m6]; exact BfsReady74.cellUpdate_ans ready5 _
    have ans6 : Holds σ6.memory dir74Ans (pr31Ctx point L).E := by
      rw [m6]; exact cellUpdate_same _ _ _
    obtain ⟨k7, σ7, e7, ans7, static7, ready7, -, hk7⟩ :=
      small74_spec_E static6 ready6 ans6 tape c σ6 rfl
    have cost7 : k7 ≤ 10000 * (2 * p31Delta n ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        625 * p31Delta n ^ 14 * n) + 64 * n + 115 := hk7.trans (small74_cost_le static6)
    obtain ⟨run8, bern8, -, static8, ready8, ans8⟩ := sampler74Prologue_exec static7
    have hΔpos : 0 < p31Delta n := by have := pr31_main_delta_ge main; omega
    have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / p31Delta n :=
      (Nat.le_div_iff_mul_le hΔpos).mpr hB
    have hBm : L.B * n * Nat.clog 2 (n + 2) ≤
        24 * n * Nat.clog 2 (n + 2) / p31Delta n * n * Nat.clog 2 (n + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBs)
    refine ⟨k5 + (4 + (k7 + 12)), sampler74PrologueStore σ7 n ((pr31Ctx point L).Δ ^ 2)
      (table74Len (pr31Ctx point L)) (regionBase n .table), L,
      Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (run8 tape c))),
      ⟨main, conn, bern8, static8, ready8 _ ready7, ans8 _ ans7, hB⟩, ?_⟩
    unfold pr31SmallSteps
    generalize 24 * n * Nat.clog 2 (n + 2) / p31Delta n * n * Nat.clog 2 (n + 2) = X at hBm ⊢
    generalize L.B * n * Nat.clog 2 (n + 2) = Y at hBm cost7
    omega
  · left
    obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds hn point 0 (p31Delta n) setup.dir
      input ready conn tape c σ hσ
    refine ⟨conn, k, ?_, hk⟩
    unfold main74Body produce74 produce74Front
    exact Exec.seqReturned (Exec.seqReturned (Exec.seqReturned e))

#print axioms pr31_main_clog_lt
#print axioms pr31_main_delta_ge
#print axioms pr31_main_n_gt_pow
#print axioms pr31_main_two_le
#print axioms pr31_main_sq_le
#print axioms pr31_main_rho_eq
#print axioms SetupDir31.rho_sq
#print axioms pr31Patch_spec
#print axioms SetupDir31.of_produceFrame
#print axioms produce74Front_spec_dir
#print axioms produce74_spec31
#print axioms pr31_succ_rpow_le_two_mul_delta
#print axioms pr31_bdCount_rpow_le
#print axioms produceSteps31_asymptotic
#print axioms pr31Body_run

end ImproveAudit
