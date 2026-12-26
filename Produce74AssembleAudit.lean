module

public import Ldd74GrpNbrAudit
public import Bdbfs74FinalAudit
public import Geom74KindAudit
public import Setup74InputAudit
public import Param74ThresholdAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def produce74Front : Stmt := .seq (total74 bfs74) (geomKind74 128)

@[expose] public def produce74Ldd : Stmt :=
  .seq (ldd74Carve bfs74) (.seq ldd74Tables ldd74GrpNbr)

@[expose] public def produce74 : Stmt := .seq produce74Front (.seq produce74Ldd (bdFinal74 bfs74))

@[expose] public def Produce74Frame (n : ℕ) (a : ℕ) : Prop :=
  a < 192 ∨ (201 ≤ a ∧ a < 208) ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .staticData ≤ a ∧ a < regionBase n .staticData + static74Cells n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (segBase n 27 ≤ a ∧ a < segBase n 27 + 14 * (n + 1))

public theorem p74_layout (n : ℕ) :
    regionBase n .input = seg n ∧ regionBase n .staticData = 3 * seg n ∧
      regionBase n .bfsWork = 4 * seg n ∧ segBase n 27 = 27 * seg n ∧ 256 + n ≤ seg n ∧
      static74Cells n ≤ seg n ∧ 28 * seg n ≤ 2 ^ wordWidth 96 n ∧ 14 * (n + 1) ≤ seg n ∧
      stVec n 44 ≤ static74Cells n := by
  obtain ⟨bI, -, bS, bB, -⟩ := static74_bases n
  obtain ⟨h27, h28, -, -, -⟩ := ld_layout n
  have c := static74Cells_le_seg n
  have ce := static74Cells_eq n
  refine ⟨bI, bS, bB, h27, low_le_seg n, c, h28, by omega, ?_⟩
  have := (static74_layout n).2.2.1
  rw [this]
  unfold static74Cells stO stL
  omega

public theorem totalFrame74_sub (n : ℕ) : ∀ a, TotalFrame74 n a → Produce74Frame n a := by
  intro a h
  unfold TotalFrame74 at h
  unfold Produce74Frame
  omega

public theorem ldFrame_sub (n : ℕ) : ∀ a, LdFrame n a → Produce74Frame n a := by
  intro a h
  obtain ⟨-, -, -, h27, -, -, -, h14, -⟩ := p74_layout n
  unfold LdFrame at h
  unfold Produce74Frame
  omega

public theorem tablesFrame_sub (n : ℕ) : ∀ a, Ldd74TablesFrame n a → Produce74Frame n a := by
  intro a h
  obtain ⟨-, -, -, h27, -, -, -, h14, h44⟩ := p74_layout n
  unfold Ldd74TablesFrame stVec at h
  unfold stVec at h44
  unfold Produce74Frame
  omega

public theorem grpNbrFrame_sub (n : ℕ) : ∀ a, Ldd74GrpNbrFrame n a → Produce74Frame n a := by
  intro a h
  obtain ⟨-, -, -, h27, -, -, -, h14, h44⟩ := p74_layout n
  unfold Ldd74GrpNbrFrame stVec at h
  unfold stVec at h44
  unfold Produce74Frame
  omega

public theorem bdFinalFrame_sub (n : ℕ) : ∀ a, BdFinal74Frame n a → Produce74Frame n a := by
  intro a h
  obtain ⟨-, -, -, h27, -, -, -, h14, h44⟩ := p74_layout n
  have e := (static74_layout n).2.2.1
  unfold BdFinal74Frame at h
  rw [← e] at h
  unfold stVec at h h44
  unfold Produce74Frame
  omega

public theorem GeomKind74Frame.frameOn {w C KA n : ℕ} {m m' : Mem w}
    (h : GeomKind74Frame C KA n m m') :
    FrameOn (fun a ↦ (C ≤ a ∧ a < C + 6) ∨ (KA ≤ a ∧ a < KA + n)) m m' :=
  fun i fi wi ↦ h i fi (by omega) (by omega)

public theorem kindFrame_sub (n : ℕ) : ∀ a, ((128 ≤ a ∧ a < 128 + 6) ∨
    (regionBase n .staticData + stVec n 0 ≤ a ∧ a < regionBase n .staticData + stVec n 0 + n)) →
    Produce74Frame n a := by
  intro a h
  obtain ⟨-, -, -, -, -, -, -, -, h44⟩ := p74_layout n
  unfold stVec at h h44
  unfold Produce74Frame
  omega

public theorem SetupDir74.of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir74 m n) (f : FrameOn (Produce74Frame n) m m') : SetupDir74 m' n := by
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

public theorem InputAt.of_produceFrame {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {point : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) point)
    (f : FrameOn (Produce74Frame n) m m') : InputAt m' (regionBase n .input) point := by
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, -⟩ := p74_layout n
  refine h.of_frame f (by omega) fun i h1 h2 ↦ ?_
  unfold Produce74Frame
  omega

public theorem produce74Front_spec {n : ℕ} (point : UDG.Spec.Input n)
    {m : Mem (wordWidth 96 n)} (setup : SetupDir74 m n)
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
  unfold produce74Front
  refine MemSpec.bind (total74_ofInput_connected_spec bfs74_seeds hn point 0 (delta74 n)
    setup.dir input ready conn) ?_
  rintro k₁ m₁ ⟨-, ready₁, f₁, c₁⟩
  have ready₁' : BfsReady74 (fun v ↦ halfCoordinates (point v)) m₁ := ready₁
  have f₁' : FrameOn (Produce74Frame n) m m₁ := f₁.mono (totalFrame74_sub n)
  have setup₁ := setup.of_produceFrame f₁'
  have input₁ := input.of_produceFrame f₁'
  refine MemSpec.mono (geomKind74_spec_word (C := 128) (by norm_num) setup₁.dir input₁) ?_
  rintro k₂ m₂ ⟨kinds, f₂, c₂⟩
  have f₂' := f₂.frameOn
  have ready₂ : BfsReady74 (fun v ↦ halfCoordinates (point v)) m₂ := by
    refine ready₁'.of_same (f₂'.same fun a h1 h2 ↦ ?_)
    unfold bfsPrivate74 at h1
    unfold stVec
    omega
  exact ⟨kinds, ready₂, f₁'.trans (f₂'.mono (kindFrame_sub n)), by omega⟩

public theorem produce74Ldd_spec {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m)
    (hΔ : 24 * Nat.clog 2 (n + 2) ≤ ctx.Δ) (hΔn : ctx.Δ ≤ n) (hc : ctx.graph.Connected) :
    MemSpec produce74Ldd m fun k m' ↦ ∃ L : StaticData74 n,
      L.Valid ctx.point ctx.Δ ∧ L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      Ldd74StaticAt m' L ∧
      (∀ (g : Fin L.G) (o : Fin 25), Holds m' (regionBase n .staticData + stVec n (19 + o) + g)
        (L.groupNeighbour ctx.point g o)) ∧
      BfsReady74 ctx.point m' ∧ Dir74 m' n ctx.Δ ∧
      InputAt m' (regionBase n .input) ctx.point ∧
      FrameOn (Produce74Frame n) m m' ∧
      Same (regionBase n .staticData + stVec n 0) (regionBase n .staticData + stVec n 0 + n) m m' ∧
      k ≤ L.B * (bfsSteps74 bs74CB n + 604 * (n + 1)) + 40 * n + 130 +
        (229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 1100 * (n + 1) + 2000) +
        (1900 * (n + 1) + 300) := by
  obtain ⟨bI, bS, bB, h27, low, -, fit, -, h44⟩ := p74_layout n
  have hnℓ := (ld_layout n).2.2.2.2
  unfold produce74Ldd
  refine MemSpec.bind (ldd74Carve_spec bfs74_core dir input ready hΔ hΔn) ?_
  rintro k₁ m₁ ⟨pArr, bArr, kCell, ready₁, dir₁, input₁, f₁, c₁⟩
  refine MemSpec.bind (ldd74Tables_spec dir₁ input₁ ready₁ hΔ hΔn hc pArr bArr kCell) ?_
  rintro k₂ m₂ ⟨L, -, -, eBd, valid, hB, st₂, ready₂, dir₂, input₂, f₂, c₂⟩
  refine MemSpec.mono (ldd74GrpNbr_spec dir₂ valid st₂ ready₂) ?_
  rintro k₃ m₃ ⟨gn, st₃, ready₃, dir₃, f₃, c₃⟩
  have kB : canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) ≤ L.B := by
    refine ((ldd74_rounds_le_bd hc hnℓ hΔn).1).trans ?_
    rw [← eBd]
    unfold StaticData74.bd
    exact Finset.card_image_le.trans (by simp)
  have mulK := Nat.mul_le_mul_right (bfsSteps74 bs74CB n + 604 * (n + 1)) kB
  have input₃ : InputAt m₃ (regionBase n .input) ctx.point :=
    input₂.of_frame f₃ (by omega) fun i h1 h2 ↦ by unfold Ldd74GrpNbrFrame stVec; omega
  have fAll : FrameOn (Produce74Frame n) m m₃ :=
    (f₁.mono (ldFrame_sub n)).trans
      ((f₂.mono (tablesFrame_sub n)).trans (f₃.mono (grpNbrFrame_sub n)))
  have sK : Same (regionBase n .staticData + stVec n 0)
      (regionBase n .staticData + stVec n 0 + n) m m₃ := by
    unfold stVec at h44 ⊢
    refine (f₁.same fun a h1 h2 ↦ ?_).trans
      ((f₂.same fun a h1 h2 ↦ ?_).trans (f₃.same fun a h1 h2 ↦ ?_))
    · unfold LdFrame
      omega
    · unfold Ldd74TablesFrame stVec
      omega
    · unfold Ldd74GrpNbrFrame stVec
      omega
  exact ⟨L, valid, hB, st₃, gn, ready₃, dir₃, input₃, fAll, sK, by omega⟩

@[expose] public def produceBound74 (n B : ℕ) : ℕ :=
  (bfsSteps74 bs74CB n + 87 * n + 74 + 63 * (n + 1)) +
    (B * (bfsSteps74 bs74CB n + 604 * (n + 1)) + 40 * n + 130 +
      (229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 1100 * (n + 1) + 2000) +
      (1900 * (n + 1) + 300)) +
    (B * (bfsSteps74 bs74CB n + 360 * (n + 1)) + 400 * (n + 1))

@[expose] public def produceSteps (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / delta74 n)

public theorem produceBound74_mono (n : ℕ) {B B' : ℕ} (h : B ≤ B') :
    produceBound74 n B ≤ produceBound74 n B' := by
  have h1 := Nat.mul_le_mul_right (bfsSteps74 bs74CB n + 604 * (n + 1)) h
  have h2 := Nat.mul_le_mul_right (bfsSteps74 bs74CB n + 360 * (n + 1)) h
  unfold produceBound74
  omega

public theorem produce74_spec {n : ℕ} (point : UDG.Spec.Input n) {m : Mem (wordWidth 96 n)}
    (setup : SetupDir74 m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (delta74 n) = 0)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (delta74 n)) L ∧
      BfsReady74 (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
        (delta74 n)).point m' ∧
      L.B * delta74 n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps n := by
  obtain ⟨bI, bS, bB, h27, low, cS, fit, -, h44⟩ := p74_layout n
  have hn : 0 < n := by have := MainPath74.two_le main; omega
  have hΔ := (MainPath74.clog_lt main).le
  have hΔn := delta74_le_self n
  have hΔpos : 0 < delta74 n := by have := MainPath74.delta_ge main; omega
  have conn₀ : (Section74Context.ofInput point 0 (delta74 n)).graph.Connected := by
    rw [Section74Context.ofInput_graph]
    exact conn
  unfold produce74
  refine MemSpec.bind (produce74Front_spec point setup input ready hn conn) ?_
  rintro k₁ m₁ ⟨kinds, ready₁, f₁, c₁⟩
  have setup₁ := setup.of_produceFrame f₁
  have input₁ := input.of_produceFrame f₁
  refine MemSpec.bind (produce74Ldd_spec (ctx := Section74Context.ofInput point 0 (delta74 n))
    setup₁.dir input₁ ready₁ hΔ hΔn conn₀) ?_
  rintro k₂ m₂ ⟨L, valid, hB, st, gn, ready₂, dir₂, input₂, f₂, sK, c₂⟩
  have setup₂ := setup₁.of_produceFrame f₂
  have kinds₂ : ∀ v : Fin n, Holds m₂ (regionBase n .staticData + stVec n 0 + v)
      (pointKind (fun v ↦ halfCoordinates (point v)) v) := fun v ↦ by
    have := v.isLt
    unfold stVec at h44 ⊢
    exact (kinds v).of_same sK (by unfold stVec; omega) (by unfold stVec; omega)
      (by unfold stVec; omega)
  refine MemSpec.mono (bdFinal74_bfs74_spec
    (ctx := Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point)) (delta74 n))
    dir₂ input₂ ready₂ valid st hΔn) ?_
  rintro k₃ m₃ ⟨post, c₃⟩
  have hE : (Section74Context.ofInput point (L.E (UDG.Spec.unitDiskGraph point))
      (delta74 n)).E = L.E (Section74Context.ofInput point
        (L.E (UDG.Spec.unitDiskGraph point)) (delta74 n)).graph := by
    rw [Section74Context.ofInput_graph]
    rfl
  have hBs : L.B ≤ 24 * n * Nat.clog 2 (n + 2) / delta74 n :=
    (Nat.le_div_iff_mul_le hΔpos).mpr hB
  have mono := produceBound74_mono n hBs
  refine ⟨L, post.static74 (Section74Context.ofInput_paper _ _ _) valid hE setup₂.width
    setup₂.rho setup₂.A setup₂.bits setup₂.small kinds₂ gn, post.ready, hB,
    f₁.trans (f₂.trans (post.frame.mono (bdFinalFrame_sub n))), ?_⟩
  unfold produceSteps
  unfold produceBound74 at mono ⊢
  omega

public theorem produceBound74_le (n B : ℕ) :
    produceBound74 n B ≤ 140000 * bfsSteps74 1 n + 254604 * (B * bfsSteps74 1 n) := by
  have hT : bfsSteps74 bs74CB n = 126698 * bfsSteps74 1 n := by
    unfold bfsSteps74
    rw [bs74CB_eq]
    ring
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  have h1 : n + 1 ≤ bfsSteps74 1 n := by
    rw [hP]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h229 : 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) = 687 * bfsSteps74 1 n := by
    rw [hP]
    ring
  have hX1 : B * (bfsSteps74 bs74CB n + 604 * (n + 1)) ≤ 127302 * (B * bfsSteps74 1 n) :=
    calc B * (bfsSteps74 bs74CB n + 604 * (n + 1)) ≤ B * (127302 * bfsSteps74 1 n) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 127302 * (B * bfsSteps74 1 n) := by ring
  have hX2 : B * (bfsSteps74 bs74CB n + 360 * (n + 1)) ≤ 127302 * (B * bfsSteps74 1 n) :=
    calc B * (bfsSteps74 bs74CB n + 360 * (n + 1)) ≤ B * (127302 * bfsSteps74 1 n) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 127302 * (B * bfsSteps74 1 n) := by ring
  unfold produceBound74
  omega

public theorem succ_rpow_le_two_mul_delta74 {n : ℕ} (hΔ : 0 < delta74 n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) ≤ 2 * (delta74 n : ℝ) := by
  have hnat : n + 1 ≤ (2 * delta74 n) ^ 18 :=
    (lt_delta74_succ_pow n).trans_le (Nat.pow_le_pow_left (by omega) 18)
  have hreal : (n : ℝ) + 1 ≤ (2 * (delta74 n : ℝ)) ^ (18 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (delta74 n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 18)
      ≤ ((2 * (delta74 n : ℝ)) ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (delta74 n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (delta74 n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (delta74 n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / delta74 n * delta74 n ≤ 24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * (delta74 n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := succ_rpow_le_two_mul_delta74 hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * (2 * (delta74 n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * (delta74 n : ℝ)) := by ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem produceSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (produceSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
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
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / delta74 n)
  have hreal : (produceSteps n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps
    exact_mod_cast hnat
  have hBy := bdCount_rpow_le n
  have hexp : ((n : ℝ) + 1) ^ (1 + ε / 2) ≤ ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) :=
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
      ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  have hBP : ((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      48 * C ^ 2 * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
    refine le_of_mul_le_mul_right ?_ y0
    calc _ = (((24 * n * Nat.clog 2 (n + 2) / delta74 n : ℕ) : ℝ) *
            ((n : ℝ) + 1) ^ ((1 : ℝ) / 18)) * (bfsSteps74 1 n : ℝ) := by ring
      _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
          mul_le_mul_of_nonneg_right hBy P0
      _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
      _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by rw [hsplit]; ring
  have hlin : 140000 * (bfsSteps74 1 n : ℝ) ≤
      140000 * (C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) := by
    have := hP.trans (mul_le_mul_of_nonneg_left hexp C0)
    linarith
  calc (produceSteps n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) +
        254604 * (48 * C ^ 2 * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) := by linarith
    _ = (140000 * C + 254604 * 48 * C ^ 2) * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by ring

#print axioms p74_layout
#print axioms totalFrame74_sub
#print axioms ldFrame_sub
#print axioms tablesFrame_sub
#print axioms grpNbrFrame_sub
#print axioms bdFinalFrame_sub
#print axioms GeomKind74Frame.frameOn
#print axioms kindFrame_sub
#print axioms SetupDir74.of_produceFrame
#print axioms InputAt.of_produceFrame
#print axioms produce74Front_spec
#print axioms produce74Ldd_spec
#print axioms produceBound74_mono
#print axioms produce74_spec
#print axioms produceBound74_le
#print axioms succ_rpow_le_two_mul_delta74
#print axioms bdCount_rpow_le
#print axioms produceSteps_asymptotic

end BaselineAudit
