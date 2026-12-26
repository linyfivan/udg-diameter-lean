module

public import BeyondImp038ShiftPatternAudit
public import BeyondImp037SmallBridgeAudit
public import BeyondImp037SmallAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038SmallBound

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035SmallCost
  BeyondImp037SmallPattern BeyondImp037SmallBridge BeyondImp038ShiftPattern

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun x hx ↦ h x (by simp [hx])
    omega

private theorem clog_le_log_add_one (b : ℕ) : Nat.clog 2 b ≤ Nat.log 2 b + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) b).le

section ClassSum

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public theorem treeNode_class_le_shift (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    (hs : Monotone (L.pieceOf ∘ L.bdAt)) (hΔ : 1 ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) {a a' : ℕ}
    (ha : L.pieceBdStart p ≤ a) (haa : a < a')
    (ha' : a' ≤ L.pieceBdStart p + L.pieceBdCount p) :
    (T.image (projKey L G Δ i0 (ivl L.B a a'))).card ≤ 73205 * (a' - a) ^ 4 * Δ ^ 3 := by
  have sub : ivl L.B a a' ⊆ L.pieceBd p := by
    rw [pieceBd_eq_ivl L hs]
    exact ivl_subset ha ha'
  have hx : 1 ≤ a' - a := by omega
  have hD3 : 1 ≤ Δ ^ 3 := Nat.one_le_pow _ _ hΔ
  have hx4 : 1 ≤ (a' - a) ^ 4 := Nat.one_le_pow _ _ hx
  rcases Nat.eq_zero_or_pos (ivl L.B a a').card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    have := (projClass_empty_block L point hG hc hclose hi0 T).2
    have h1 : 1 ≤ (a' - a) ^ 4 * Δ ^ 3 := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    calc _ ≤ 1 := this
      _ ≤ 73205 * ((a' - a) ^ 4 * Δ ^ 3) := by omega
      _ = 73205 * (a' - a) ^ 4 * Δ ^ 3 := by ring
  · refine (projClass_card_le_shift L point hG hc hclose hi0 sub T hΔ hpos).trans ?_
    have hm := card_ivl_le L.B a a'
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 4))

public theorem treeClassSum_le_shift_clog (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    (hs : Monotone (L.pieceOf ∘ L.bdAt)) (hΔ : 1 ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) :
    treeClassSum L G Δ i0 T (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) ≤
      73205 * (Nat.clog 2 (L.pieceBdCount p) + 1) * Δ ^ 3 * L.pieceBdCount p ^ 4 := by
  have pos : 1 ≤ L.pieceBdCount p := Finset.card_pos.mpr ⟨i0, hi0⟩
  set lo := L.pieceBdStart p
  set b := L.pieceBdCount p
  have step : treeClassSum L G Δ i0 T lo (lo + b) ≤
      ((treeNodes lo (lo + b)).map fun A ↦ 73205 * Δ ^ 3 * (A.2 - A.1) ^ 4).sum := by
    unfold treeClassSum
    refine list_sum_map_le _ _ _ fun A hA ↦ ?_
    have hm := mem_treeNodes (by omega) hA
    refine (treeNode_class_le_shift L point hG hc hclose hs hΔ hi0 T hm.1 hm.2.1 hm.2.2).trans
      (le_of_eq (by ring))
  rw [List.sum_map_mul_left] at step
  have tp := treePow4_le (lo := lo) (hi := lo + b) (by omega)
  have e : lo + b - lo = b := by omega
  rw [e] at tp
  calc treeClassSum L G Δ i0 T lo (lo + b)
      ≤ 73205 * Δ ^ 3 * ((treeNodes lo (lo + b)).map fun A ↦ (A.2 - A.1) ^ 4).sum := step
    _ ≤ 73205 * Δ ^ 3 * ((Nat.clog 2 b + 1) * b ^ 4) := Nat.mul_le_mul_left _ tp
    _ = 73205 * (Nat.clog 2 b + 1) * Δ ^ 3 * b ^ 4 := by ring

public theorem treeClassSum_le_shift (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    (hs : Monotone (L.pieceOf ∘ L.bdAt)) (hΔ : 1 ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) :
    treeClassSum L G Δ i0 T (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) ≤
      146410 * (Nat.log 2 (L.pieceBdCount p) + 1) * Δ ^ 3 * L.pieceBdCount p ^ 4 := by
  refine (treeClassSum_le_shift_clog L point hG hc hclose hs hΔ hi0 T).trans ?_
  have hcl := clog_le_log_add_one (L.pieceBdCount p)
  have h2 : Nat.clog 2 (L.pieceBdCount p) + 1 ≤ 2 * (Nat.log 2 (L.pieceBdCount p) + 1) := by
    omega
  calc 73205 * (Nat.clog 2 (L.pieceBdCount p) + 1) * Δ ^ 3 * L.pieceBdCount p ^ 4
      = 73205 * (Nat.clog 2 (L.pieceBdCount p) + 1) * (Δ ^ 3 * L.pieceBdCount p ^ 4) := by ring
    _ ≤ 73205 * (2 * (Nat.log 2 (L.pieceBdCount p) + 1)) * (Δ ^ 3 * L.pieceBdCount p ^ 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 146410 * (Nat.log 2 (L.pieceBdCount p) + 1) * Δ ^ 3 * L.pieceBdCount p ^ 4 := by ring

public theorem rootClass_le_shift (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) (hΔ : 1 ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) :
    (T.image (projKey L G Δ i0 (L.pieceBd p))).card ≤ 73205 * (L.pieceBd p).card ^ 4 * Δ ^ 3 :=
  projClass_card_le_shift L point hG hc hclose hi0 subset_rfl T hΔ
    (Finset.card_pos.mpr ⟨i0, hi0⟩)

end ClassSum

public theorem pattern38_le {b Δ π S : ℕ} (hbΔ : b < Δ) (hπ : π ≤ 73205 * b ^ 4 * Δ ^ 3)
    (hS : S ≤ 146410 * (Nat.log 2 b + 1) * Δ ^ 3 * b ^ 4) :
    S + π ≤ 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 := by
  have hlog : Nat.log 2 b ≤ Nat.log 2 Δ := Nat.log_mono_right hbΔ.le
  have hb4 : b ^ 4 ≤ Δ ^ 4 := Nat.pow_le_pow_left hbΔ.le 4
  have hS' : S ≤ 146410 * ((Nat.log 2 Δ + 1) * Δ ^ 7) :=
    calc S ≤ 146410 * (Nat.log 2 b + 1) * Δ ^ 3 * b ^ 4 := hS
      _ ≤ 146410 * (Nat.log 2 Δ + 1) * Δ ^ 3 * Δ ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hb4
      _ = 146410 * ((Nat.log 2 Δ + 1) * Δ ^ 7) := by ring
  have hπ' : π ≤ 73205 * ((Nat.log 2 Δ + 1) * Δ ^ 7) :=
    calc π ≤ 73205 * b ^ 4 * Δ ^ 3 := hπ
      _ ≤ 73205 * Δ ^ 4 * Δ ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb4)
      _ = 73205 * (1 * Δ ^ 7) := by ring
      _ ≤ 73205 * ((Nat.log 2 Δ + 1) * Δ ^ 7) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  calc S + π ≤ 219615 * ((Nat.log 2 Δ + 1) * Δ ^ 7) := by omega
    _ = 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 := by ring

public theorem smallPieceCost37_le_shift {c k b N ℓ π S Δ : ℕ} (hbk : b ≤ k)
    (hk : k < Δ ^ 2) (hbΔ : b < Δ) (hπ : π ≤ 73205 * b ^ 4 * Δ ^ 3)
    (hS : S ≤ 146410 * (Nat.log 2 b + 1) * Δ ^ 3 * b ^ 4) :
    smallPieceCost37 c k b N ℓ π S ≤
      c * (2 * Δ ^ 4 * k + b * N * ℓ + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * k) := by
  have hk2 : k ^ 2 ≤ Δ ^ 4 := by
    have := Nat.pow_le_pow_left hk.le 2
    rw [← pow_mul] at this
    simpa using this
  have h3 : k ^ 3 ≤ Δ ^ 4 * k := by
    calc k ^ 3 = k ^ 2 * k := by ring
      _ ≤ Δ ^ 4 * k := Nat.mul_le_mul_right k hk2
  have hkbk : k * b * k ≤ Δ ^ 4 * k :=
    calc k * b * k ≤ k * k * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left k hbk)
      _ = k ^ 3 := by ring
      _ ≤ Δ ^ 4 * k := h3
  have hSπ : k * (S + π) ≤ 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * k := by
    calc k * (S + π) ≤ k * (219615 * (Nat.log 2 Δ + 1) * Δ ^ 7) :=
          Nat.mul_le_mul_left _ (pattern38_le hbΔ hπ hS)
      _ = 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * k := by ring
  unfold smallPieceCost37
  calc c * k ^ 3 + c * b * N * ℓ + c * k * b * k + c * k * (S + π)
      = c * (k ^ 3 + b * N * ℓ + k * b * k + k * (S + π)) := by ring
    _ ≤ c * (Δ ^ 4 * k + b * N * ℓ + Δ ^ 4 * k + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * k) := by
        apply Nat.mul_le_mul_left
        omega
    _ = c * (2 * Δ ^ 4 * k + b * N * ℓ + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * k) := by ring

public theorem sum_smallPieceCost37_le_shift {n : ℕ} (L : StaticData74 n)
    (inj : Function.Injective L.bdAt) {c ℓ Δ : ℕ} (π S : Fin L.count → ℕ)
    (hπ : ∀ p, Small35 L Δ p → π p ≤ 73205 * (L.pieceBd p).card ^ 4 * Δ ^ 3)
    (hS : ∀ p, Small35 L Δ p →
      S p ≤ 146410 * (Nat.log 2 (L.pieceBd p).card + 1) * Δ ^ 3 * (L.pieceBd p).card ^ 4) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
        smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n ℓ (π p) (S p) ≤
      c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * n) := by
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
          (c * (2 * Δ ^ 4 + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7) * (L.piece p).card +
            c * (n * ℓ) * (L.pieceBd p).card) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have small := (Finset.mem_filter.mp hp).2
        obtain ⟨hk, hb⟩ := small
        rw [L.pieceBdCount_eq] at hb
        exact (smallPieceCost37_le_shift (L.card_pieceBd_le inj p) hk hb
          (hπ p ⟨hk, hb⟩) (hS p ⟨hk, hb⟩)).trans (le_of_eq (by ring))
    _ ≤ ∑ p, (c * (2 * Δ ^ 4 + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7) * (L.piece p).card +
          c * (n * ℓ) * (L.pieceBd p).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = c * (2 * Δ ^ 4 + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7) * n + c * (n * ℓ) * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.sum_card_piece,
          L.sum_card_pieceBd]
    _ = c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 219615 * (Nat.log 2 Δ + 1) * Δ ^ 7 * n) := by ring

public theorem sum_smallPieceCost37_le_shift_static {w : ℕ} {m : Mem w} {n : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} (h : Static74 m ctx L) {c ℓ : ℕ}
    (i0 : Fin L.count → Fin L.B) (hi0 : ∀ p, i0 p ∈ L.pieceBd p)
    (T : Fin L.count → Finset (Fin n)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n ℓ
          ((T p).image (projKey L ctx.graph ctx.Δ (i0 p) (L.pieceBd p))).card
          (treeClassSum L ctx.graph ctx.Δ (i0 p) (T p) (L.pieceBdStart p)
            (L.pieceBdStart p + L.pieceBdCount p)) ≤
      c * (2 * ctx.Δ ^ 4 * n + L.B * n * ℓ +
        219615 * (Nat.log 2 ctx.Δ + 1) * ctx.Δ ^ 7 * n) := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  have hv := h.valid
  have hΔ : ∀ p, Small35 L ctx.Δ p → 1 ≤ ctx.Δ := fun p small ↦ by
    have := small.2
    omega
  refine sum_smallPieceCost37_le_shift L hv.bd_inj _ _
    (fun p small ↦ rootClass_le_shift L ctx.point rfl hc hclose (hΔ p small) (hi0 p) (T p))
    (fun p small ↦ ?_)
  rw [← L.pieceBdCount_eq]
  exact treeClassSum_le_shift L ctx.point rfl hc hclose hv.bd_sorted (hΔ p small) (hi0 p) (T p)

public theorem sum_smPieceBound37_le_shift {n w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p ≤
      Csm * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        219615 * (Nat.log 2 ctx.Δ + 1) * ctx.Δ ^ 7 * n) := by
  have v := h.valid
  let i0 : Fin L.count → Fin L.B := fun p ↦ ⟨L.pieceBdStart p, pieceBdStart_lt_of_static h p⟩
  have hi0 : ∀ p, i0 p ∈ L.pieceBd p := fun p ↦ by
    have pos : 1 ≤ L.pieceBdCount p := by
      rw [L.pieceBdCount_eq]
      exact Finset.card_pos.mpr (L.pieceBd_nonempty v.rep_bd v.rep_mem p)
    exact (L.mem_pieceBd_iff v.bd_sorted).mpr ⟨le_rfl, by simp only [i0]; omega⟩
  rw [Finset.sum_congr rfl fun p _ ↦ smPieceBound37_eq Csm ctx L p (i0 p) rfl]
  exact sum_smallPieceCost37_le_shift_static h (c := Csm) (ℓ := Nat.clog 2 (n + 2)) i0 hi0
    (fun p ↦ smOutside37 L p)

public theorem pf38_small_bridge {n d B : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hd8 : d ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hb : B * d ≤ 24 * n * Nat.clog 2 (n + 2)) :
    2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 219615 * (Nat.log 2 d + 1) * d ^ 7 * n ≤
      219618 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n) := by
  have hF : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  have hBle : B ≤ 24 * n * Nat.clog 2 (n + 2) / d := (Nat.le_div_iff_mul_le hd).mpr hb
  have hd7 : d ^ 7 ≤ 24 * n * Nat.clog 2 (n + 2) / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [← pow_succ]; exact hd8)
  have hd47 : d ^ 4 ≤ d ^ 7 := Nat.pow_le_pow_right hd (by norm_num)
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
  generalize 24 * n * Nat.clog 2 (n + 2) / d = Bh at hBle hd7 ⊢
  generalize bfsSteps74 1 n = F at hnF hnlF hlnF ⊢
  have t1 : d ^ 4 * n ≤ Bh * F := Nat.mul_le_mul (hd47.trans hd7) hnF
  have t2 : B * n * Nat.clog 2 (n + 2) ≤ Bh * F := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hBle hnlF
  have t3 : (Nat.log 2 d + 1) * d ^ 7 * n ≤ Bh * F := by
    calc (Nat.log 2 d + 1) * d ^ 7 * n = d ^ 7 * ((Nat.log 2 d + 1) * n) := by ring
      _ ≤ Bh * F := Nat.mul_le_mul hd7 hlnF
  have e : 2 * d ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 219615 * (Nat.log 2 d + 1) * d ^ 7 * n =
      2 * (d ^ 4 * n) + B * n * Nat.clog 2 (n + 2) + 219615 * ((Nat.log 2 d + 1) * d ^ 7 * n) := by
    ring
  rw [e]
  generalize d ^ 4 * n = a at t1 ⊢
  generalize B * n * Nat.clog 2 (n + 2) = b at t2 ⊢
  generalize (Nat.log 2 d + 1) * d ^ 7 * n = c at t3 ⊢
  generalize Bh * F = X at t1 t2 t3 ⊢
  omega

@[expose] public def pr38SmallStepsOf (Csm d n : ℕ) : ℕ :=
  Csm * (219618 * ((24 * n * Nat.clog 2 (n + 2) / d) * bfsSteps74 1 n)) + 108 * n + 115

public theorem sum_smPieceBound37_le_gen38 {n w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) (hdn : ctx.Δ ≤ n)
    (hd8 : ctx.Δ ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p ≤
      Csm * (219618 * ((24 * n * Nat.clog 2 (n + 2) / ctx.Δ) * bfsSteps74 1 n)) := by
  rcases Nat.eq_zero_or_pos ctx.Δ with h0 | hd
  · have e : Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p) = ∅ := by
      refine Finset.filter_false_of_mem fun p _ hs ↦ ?_
      have := hs.1
      rw [h0] at this
      simp at this
    rw [e, Finset.sum_empty]
    exact Nat.zero_le _
  · exact (sum_smPieceBound37_le_shift h Csm).trans
      (Nat.mul_le_mul_left Csm (pf38_small_bridge hd hdn hd8 hB))

open ImproveAudit BeyondImp035Flags BeyondImp035Small BeyondImp037SmPiece BeyondImp037Small in

public theorem small37_spec_steps38 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hsq : ctx.Δ ^ 2 ≤ n) (hd8 : ctx.Δ ^ 8 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ pr38SmallStepsOf cSm37 ctx.Δ n := by
  have hdn : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have hs := sum_smPieceBound37_le_gen38 h cSm37 hdn hd8 hB
  have hc := small37_cost_le h
  refine MemSpec.mono (small37_spec_E h rdy hsq c208) fun _ _ ⟨a, s, r, f, k⟩ ↦
    ⟨a, s, r, f, ?_⟩
  unfold pr38SmallStepsOf
  omega

end BeyondImp038SmallBound

example : 2 + 1 + 219615 = 219618 ∧ 146410 + 73205 = 219615 ∧ 2 * 73205 = 146410 := by
  norm_num

#print axioms BeyondImp038SmallBound.treeNode_class_le_shift
#print axioms BeyondImp038SmallBound.treeClassSum_le_shift_clog
#print axioms BeyondImp038SmallBound.treeClassSum_le_shift
#print axioms BeyondImp038SmallBound.rootClass_le_shift
#print axioms BeyondImp038SmallBound.pattern38_le
#print axioms BeyondImp038SmallBound.smallPieceCost37_le_shift
#print axioms BeyondImp038SmallBound.sum_smallPieceCost37_le_shift
#print axioms BeyondImp038SmallBound.sum_smallPieceCost37_le_shift_static
#print axioms BeyondImp038SmallBound.sum_smPieceBound37_le_shift
#print axioms BeyondImp038SmallBound.pf38_small_bridge
#print axioms BeyondImp038SmallBound.sum_smPieceBound37_le_gen38
#print axioms BeyondImp038SmallBound.small37_spec_steps38
