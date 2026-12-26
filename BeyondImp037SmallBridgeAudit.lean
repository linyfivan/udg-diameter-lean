module

public import BeyondImp037SmallPatternAudit
public import BeyondImp037ParamAudit
public import Small74ClassesAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmallBridge

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035SmallCost
  BeyondImp037SmallPattern BeyondImp037Param

public theorem pf37_small_bridge {n d B : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hd9 : d ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 3217 * (Nat.log 2 d + 1) * d ^ 8 * n ≤
      3220 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n) := by
  have hF : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  have hBle : B ≤ 24 * n * Nat.clog 2 (n + 2) / d := (Nat.le_div_iff_mul_le hd).mpr hb
  have hd8 : d ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2) / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [← pow_succ]; exact hd9)
  have hd48 : d ^ 4 ≤ d ^ 8 := Nat.pow_le_pow_right hd (by norm_num)
  have hlog : Nat.log 2 d ≤ Nat.clog 2 (n + 2) :=
    (Nat.log_mono_right (by omega : d ≤ n + 2)).trans (Nat.log_le_clog 2 (n + 2))
  have hnF : n ≤ bfsSteps74 1 n := by
    rw [hF]
    nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]
  have hnlF : n * Nat.clog 2 (n + 2) ≤ bfsSteps74 1 n := by
    rw [hF]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlnF : (Nat.log 2 d + 1) * n ≤ bfsSteps74 1 n := by
    rw [hF, mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  generalize 24 * n * Nat.clog 2 (n + 2) / d = Bh at hBle hd8 ⊢
  generalize bfsSteps74 1 n = F at hnF hnlF hlnF ⊢
  have t1 : d ^ 4 * n ≤ Bh * F := Nat.mul_le_mul (hd48.trans hd8) hnF
  have t2 : B * n * Nat.clog 2 (n + 2) ≤ Bh * F := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hBle hnlF
  have t3 : (Nat.log 2 d + 1) * d ^ 8 * n ≤ Bh * F := by
    calc (Nat.log 2 d + 1) * d ^ 8 * n = d ^ 8 * ((Nat.log 2 d + 1) * n) := by ring
      _ ≤ Bh * F := Nat.mul_le_mul hd8 hlnF
  have e : 2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 3217 * (Nat.log 2 d + 1) * d ^ 8 * n =
      2 * (d ^ 4 * n) + B * n * Nat.clog 2 (n + 2) + 3217 * ((Nat.log 2 d + 1) * d ^ 8 * n) := by
    ring
  rw [e]
  generalize d ^ 4 * n = a at t1 ⊢
  generalize B * n * Nat.clog 2 (n + 2) = b at t2 ⊢
  generalize (Nat.log 2 d + 1) * d ^ 8 * n = c at t3 ⊢
  generalize Bh * F = X at t1 t2 t3 ⊢
  omega

@[expose] public def pr37SmallStepsOf (Csm d n : ℕ) : ℕ :=
  Csm * (3220 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n)) + 108 * n + 115

public theorem pf37_small_cost_le {Csm n d B : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hd9 : d ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    Csm * (2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 3217 * (Nat.log 2 d + 1) * d ^ 8 * n) +
        108 * n + 115 ≤ pr37SmallStepsOf Csm d n := by
  have br := Nat.mul_le_mul_left Csm (pf37_small_bridge hd hdn hd9 hb)
  unfold pr37SmallStepsOf
  omega

public theorem pf37_small_cost_le_p37 {Csm n B : ℕ} (hn : 7 ≤ n)
    (hb : B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    Csm * (2 * p37Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) +
        3217 * (Nat.log 2 (p37Delta n) + 1) * p37Delta n ^ 8 * n) + 108 * n + 115 ≤
      pr37SmallStepsOf Csm (p37Delta n) n :=
  pf37_small_cost_le (p37Delta_pos (by omega)) (p37Delta_le_self n) (p37Delta_pow_nine_le hn) hb

public theorem pf37_small_cost_le_main {Csm n B : ℕ} (main : smallFlag74 n (p37Delta n) = 0)
    (hb : B * p37Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    Csm * (2 * p37Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) +
        3217 * (Nat.log 2 (p37Delta n) + 1) * p37Delta n ^ 8 * n) + 108 * n + 115 ≤
      pr37SmallStepsOf Csm (p37Delta n) n := by
  have := p37t_main_n_gt_pow main
  have : (7 : ℕ) ≤ 24 ^ 9 := by norm_num
  exact pf37_small_cost_le_p37 (by omega) hb

section Classes

variable {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

@[expose] public def smOutside37 (p : Fin L.count) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ L.pieceOf t ≠ p

public theorem mem_smOutside37 {p : Fin L.count} {t : Fin n} :
    t ∈ smOutside37 L p ↔ L.pieceOf t ≠ p := by
  simp [smOutside37]

public theorem projKey_eq_iff (A : Finset (Fin L.B)) (t t' : Fin n) :
    projKey L G Δ i0 A t = projKey L G Δ i0 A t' ↔
      ∀ i ∈ A, L.classKey G Δ i0 i t = L.classKey G Δ i0 i t' := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [projKey, hi] using this
  · intro h
    funext i
    unfold projKey
    split_ifs with hi
    · exact h i hi
    · rfl

public theorem rootKey_injective {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c') :
    Function.Injective (projKey L G Δ i0 (L.pieceBd p) ∘ rep) := fun c c' h ↦
  hdist c c' ((projKey_eq_iff L G Δ i0 _ _ _).mp h)

public theorem rep_injective_of_keys {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c') :
    Function.Injective rep :=
  (rootKey_injective L G Δ i0 rep hdist).of_comp

public theorem top_eq_rootClasses {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c') :
    top = ((Finset.univ.image rep).image (projKey L G Δ i0 (L.pieceBd p))).card := by
  rw [Finset.image_image, Finset.card_image_of_injective _ (rootKey_injective L G Δ i0 rep hdist),
    Finset.card_univ, Fintype.card_fin]

public theorem subset_smOutside37_of_repCover {p : Fin L.count} {R : Finset (Fin n)}
    (hcov : L.RepCover G Δ p i0 R) : R ⊆ smOutside37 L p := fun r hr ↦
  (mem_smOutside37 L).mpr (hcov.1 r hr)

public theorem projClass_mono (A : Finset (Fin L.B)) {R T : Finset (Fin n)} (hRT : R ⊆ T) :
    (R.image (projKey L G Δ i0 A)).card ≤ (T.image (projKey L G Δ i0 A)).card :=
  Finset.card_le_card (Finset.image_subset_image hRT)

public theorem top_le_of_subset {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c')
    {T : Finset (Fin n)} (hT : Finset.univ.image rep ⊆ T) :
    top ≤ (T.image (projKey L G Δ i0 (L.pieceBd p))).card := by
  rw [top_eq_rootClasses L G Δ i0 rep hdist]
  exact projClass_mono L G Δ i0 _ hT

public theorem top_le_canonical {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hcov : L.RepCover G Δ p i0 (Finset.univ.image rep))
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c') :
    top ≤ ((smOutside37 L p).image (projKey L G Δ i0 (L.pieceBd p))).card :=
  top_le_of_subset L G Δ i0 rep hdist (subset_smOutside37_of_repCover L G Δ i0 hcov)

public theorem rootClasses_eq_of_repCover {p : Fin L.count} {R : Finset (Fin n)}
    (hcov : L.RepCover G Δ p i0 R) :
    R.image (projKey L G Δ i0 (L.pieceBd p)) =
      (smOutside37 L p).image (projKey L G Δ i0 (L.pieceBd p)) := by
  apply le_antisymm (Finset.image_subset_image (subset_smOutside37_of_repCover L G Δ i0 hcov))
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r, hr, hkey, -⟩ := hcov.2 t ((mem_smOutside37 L).mp ht)
  exact Finset.mem_image.mpr ⟨r, hr, (projKey_eq_iff L G Δ i0 _ _ _).mpr hkey⟩

public theorem top_eq_canonical {p : Fin L.count} {top : ℕ} (rep : Fin top → Fin n)
    (hcov : L.RepCover G Δ p i0 (Finset.univ.image rep))
    (hdist : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i (rep c) =
      L.classKey G Δ i0 i (rep c')) → c = c') :
    top = ((smOutside37 L p).image (projKey L G Δ i0 (L.pieceBd p))).card := by
  rw [top_eq_rootClasses L G Δ i0 rep hdist, rootClasses_eq_of_repCover L G Δ i0 hcov]

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun x hx ↦ h x (by simp [hx])
    omega

public theorem treeClassSum_mono {R T : Finset (Fin n)} (hRT : R ⊆ T) (lo hi : ℕ) :
    treeClassSum L G Δ i0 R lo hi ≤ treeClassSum L G Δ i0 T lo hi := by
  unfold treeClassSum
  exact list_sum_map_le _ _ _ fun A _ ↦ projClass_mono L G Δ i0 _ hRT

end Classes

public theorem scProgram_spec_root37 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) {W : ℕ} (hW : segBase n 27 ≤ W)
    (hW' : W + 9 * (n + 1) ≤ segBase n 28) (c160 : Holds m 160 p) (c161 : Holds m 161 W) :
    MemSpec scProgram m fun k m' ↦
      ∃ top : ℕ, ∃ rep : Fin top → Fin n,
        Holds m' 169 top ∧ (∀ c : Fin top, Holds m' (W + 8 * n + 9 + c) (rep c)) ∧
        L.RepCover ctx.graph ctx.Δ p i0 (Finset.univ.image rep) ∧
        Finset.univ.image rep ⊆ smOutside37 L p ∧
        top = ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ (W ≤ x ∧ x < W + 9 * (n + 1))) m m' ∧
        k ≤ 2000 * (L.pieceBdCount p * ((n + 1) * (Nat.clog 2 (n + 2) + 1))) + 2000 :=
  MemSpec.mono (scProgram_spec h p i0 hi0 hW hW' c160 c161)
    fun _ _ ⟨top, rep, a, b, cov, dist, _, f, k⟩ ↦
      ⟨top, rep, a, b, cov, subset_smOutside37_of_repCover L _ _ _ cov,
        top_eq_canonical L _ _ _ rep cov dist, f, k⟩

section Bound

variable {n : ℕ}

@[expose] public noncomputable def smPieceBound37 (Csm : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  if h : L.pieceBdStart p < L.B then
    smallPieceCost37 Csm (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
      ((smOutside37 L p).image
        (projKey L ctx.graph ctx.Δ ⟨L.pieceBdStart p, h⟩ (L.pieceBd p))).card
      (treeClassSum L ctx.graph ctx.Δ ⟨L.pieceBdStart p, h⟩ (smOutside37 L p)
        (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p))
  else smallPieceCost37 Csm (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2)) 0 0

public theorem pieceBdStart_lt_of_static {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (p : Fin L.count) : L.pieceBdStart p < L.B := by
  have v := h.valid
  have pos : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty v.rep_bd v.rep_mem p)
  have := sc_bd_le L p
  omega

public theorem smPieceBound37_eq (Csm : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (i0 : Fin L.B) (hi0 : (i0 : ℕ) = L.pieceBdStart p) :
    smPieceBound37 Csm ctx L p =
      smallPieceCost37 Csm (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
        ((smOutside37 L p).image (projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card
        (treeClassSum L ctx.graph ctx.Δ i0 (smOutside37 L p)
          (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p)) := by
  have hlt : L.pieceBdStart p < L.B := hi0 ▸ i0.isLt
  have e : (⟨L.pieceBdStart p, hlt⟩ : Fin L.B) = i0 := Fin.ext hi0.symm
  unfold smPieceBound37
  rw [dite_eq_left_of_eq_true (eq_true hlt), e]

public theorem sum_smPieceBound37_le {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p ≤
      Csm * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        3217 * (Nat.log 2 ctx.Δ + 1) * ctx.Δ ^ 8 * n) := by
  have v := h.valid
  let i0 : Fin L.count → Fin L.B := fun p ↦ ⟨L.pieceBdStart p, pieceBdStart_lt_of_static h p⟩
  have hi0 : ∀ p, i0 p ∈ L.pieceBd p := fun p ↦ by
    have pos : 1 ≤ L.pieceBdCount p := by
      rw [L.pieceBdCount_eq]
      exact Finset.card_pos.mpr (L.pieceBd_nonempty v.rep_bd v.rep_mem p)
    exact (L.mem_pieceBd_iff v.bd_sorted).mpr ⟨le_rfl, by simp only [i0]; omega⟩
  rw [Finset.sum_congr rfl fun p _ ↦ smPieceBound37_eq Csm ctx L p (i0 p) rfl]
  exact sum_smallPieceCost37_le_static h (c := Csm) (ℓ := Nat.clog 2 (n + 2)) i0 hi0
    (fun p ↦ smOutside37 L p)

public theorem sum_smPieceBound37_le_bridge {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) (hd : 0 < ctx.Δ) (hdn : ctx.Δ ≤ n)
    (hd9 : ctx.Δ ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p ≤
      Csm * (3220 * ((24 * n * Nat.clog 2 (n + 2) / ctx.Δ) * bfsSteps74 1 n)) :=
  (sum_smPieceBound37_le h Csm).trans
    (Nat.mul_le_mul_left Csm (pf37_small_bridge hd hdn hd9 hB))

public theorem sum_smPieceBound37_le_p37 {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) (hΔ : ctx.Δ = p37Delta n)
    (hn : 7 ≤ n) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p + 108 * n + 115 ≤ pr37SmallStepsOf Csm (p37Delta n) n := by
  have hd : 0 < ctx.Δ := hΔ ▸ p37Delta_pos (by omega)
  have hdn : ctx.Δ ≤ n := hΔ ▸ p37Delta_le_self n
  have hd9 : ctx.Δ ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2) := hΔ ▸ p37Delta_pow_nine_le hn
  have := sum_smPieceBound37_le_bridge h Csm hd hdn hd9 hB
  rw [hΔ] at this ⊢
  unfold pr37SmallStepsOf
  omega

end Bound

end BeyondImp037SmallBridge

#print axioms BeyondImp037SmallBridge.pf37_small_bridge
#print axioms BeyondImp037SmallBridge.pf37_small_cost_le
#print axioms BeyondImp037SmallBridge.pf37_small_cost_le_p37
#print axioms BeyondImp037SmallBridge.pf37_small_cost_le_main
#print axioms BeyondImp037SmallBridge.mem_smOutside37
#print axioms BeyondImp037SmallBridge.projKey_eq_iff
#print axioms BeyondImp037SmallBridge.rootKey_injective
#print axioms BeyondImp037SmallBridge.rep_injective_of_keys
#print axioms BeyondImp037SmallBridge.top_eq_rootClasses
#print axioms BeyondImp037SmallBridge.subset_smOutside37_of_repCover
#print axioms BeyondImp037SmallBridge.projClass_mono
#print axioms BeyondImp037SmallBridge.top_le_of_subset
#print axioms BeyondImp037SmallBridge.top_le_canonical
#print axioms BeyondImp037SmallBridge.rootClasses_eq_of_repCover
#print axioms BeyondImp037SmallBridge.top_eq_canonical
#print axioms BeyondImp037SmallBridge.treeClassSum_mono
#print axioms BeyondImp037SmallBridge.scProgram_spec_root37
#print axioms BeyondImp037SmallBridge.pieceBdStart_lt_of_static
#print axioms BeyondImp037SmallBridge.smPieceBound37_eq
#print axioms BeyondImp037SmallBridge.sum_smPieceBound37_le
#print axioms BeyondImp037SmallBridge.sum_smPieceBound37_le_bridge
#print axioms BeyondImp037SmallBridge.sum_smPieceBound37_le_p37
