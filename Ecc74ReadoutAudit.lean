module

public import Round74SpecAudit
public import Small74LogicAudit
import all BaselineSpec

namespace BaselineAudit
open UDG.Ram

section readout
variable {n : ℕ}

@[expose] public noncomputable def pieceFar74 (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) : ℕ :=
  (L.piece p).sup fun v ↦ (pieceGround74 ctx L p).sup (ctx.graph.dist v)

public theorem radius_toNat74 (ctx : Section74Context n) (j : ℕ) :
    (ctx.radius j).toNat = ctx.E - 4 * ctx.Δ + j + 1 ∧ 0 < ctx.radius j := by
  have h := ctx.r0_spec.1
  unfold Section74Context.radius
  omega

public theorem clipRow74_cumulative_eq (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (v : Fin n) :
    clipRow74 ctx L j p (.cumulative ctx.σ) v =
      signedBall ctx.graph (ctx.radius j) v ∩ ↑(pieceGround74 ctx L p) := by
  unfold clipRow74
  rw [roundBallRow_allTypes ctx.graph ctx.kind ctx.cover (radius_toNat74 ctx j).2]

public theorem clipRow74_ne_iff (ctx : Section74Context n) (L : StaticData74 n)
    (hc : ctx.graph.Connected) (j : ℕ) (p : Fin L.count) (v : Fin n) :
    clipRow74 ctx L j p (.cumulative ctx.σ) v ≠ ↑(pieceGround74 ctx L p) ↔
      ctx.E - 4 * ctx.Δ + j + 1 < (pieceGround74 ctx L p).sup (ctx.graph.dist v) := by
  obtain ⟨rt, pos⟩ := radius_toNat74 ctx j
  rw [clipRow74_cumulative_eq, Finset.lt_sup_iff]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    refine Set.inter_eq_right.mpr fun t ht ↦ ⟨pos.le, ?_⟩
    rw [← (hc v t).coe_dist_eq_edist, rt]
    exact_mod_cast hno t (Finset.mem_coe.mp ht)
  · rintro ⟨t, ht, far⟩ heq
    have mem : t ∈ signedBall ctx.graph (ctx.radius j) v ∩ ↑(pieceGround74 ctx L p) := by
      rw [heq]
      exact Finset.mem_coe.mpr ht
    have le := mem.1.2
    rw [← (hc v t).coe_dist_eq_edist, rt] at le
    have le' : ctx.graph.dist v t ≤ ctx.E - 4 * ctx.Δ + j + 1 := by exact_mod_cast le
    omega

public theorem pieceReadout74_eq (ctx : Section74Context n) (L : StaticData74 n)
    (hc : ctx.graph.Connected) (j : ℕ) (p : Fin L.count) :
    pieceReadout74 ctx L j p =
      if ctx.E - 4 * ctx.Δ + j + 1 < pieceFar74 ctx L p then ctx.E - 4 * ctx.Δ + j + 2
      else 0 := by
  have iff : (∃ v ∈ L.piece p, clipRow74 ctx L j p (.cumulative ctx.σ) v ≠
      ↑(pieceGround74 ctx L p)) ↔ ctx.E - 4 * ctx.Δ + j + 1 < pieceFar74 ctx L p := by
    rw [pieceFar74, Finset.lt_sup_iff]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ clipRow74_ne_iff ctx L hc j p v
  have rt := (radius_toNat74 ctx j).1
  unfold pieceReadout74
  split_ifs with h1 h2 h2
  · omega
  · exact absurd (iff.mp h1) h2
  · exact absurd (iff.mpr h2) h1
  · rfl

public theorem window_sup_eq (R0 W M : ℕ) (hM : M ≤ R0 + W) :
    (Finset.range W).sup (fun j ↦ if R0 + j + 1 < M then R0 + j + 2 else 0) =
      if R0 + 1 < M then M else 0 := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    split_ifs <;> omega
  · split_ifs with h
    · refine Finset.le_sup_of_le (b := M - R0 - 2) (Finset.mem_range.mpr (by omega)) ?_
      show M ≤ if R0 + (M - R0 - 2) + 1 < M then R0 + (M - R0 - 2) + 2 else 0
      split_ifs <;> omega
    · exact Nat.zero_le _

public theorem answerAfter74_eq_sup (ctx : Section74Context n) (L : StaticData74 n)
    (ans0 J : ℕ) :
    answerAfter74 ctx L ans0 J = max ans0 ((Finset.range J).sup (roundReadout74 ctx L)) := by
  induction J with
  | zero => simp [answerAfter74]
  | succ J ih =>
    rw [answerAfter74, ih, Finset.range_add_one, Finset.sup_insert]
    omega

public theorem roundReadout74_sup_comm (ctx : Section74Context n) (L : StaticData74 n) (W : ℕ) :
    (Finset.range W).sup (roundReadout74 ctx L) =
      (largePieces74 ctx L).sup fun p ↦ (Finset.range W).sup fun j ↦ pieceReadout74 ctx L j p := by
  unfold roundReadout74
  exact Finset.sup_comm _ _ _

end readout

namespace Static74

variable {w : ℕ} {m : Mem w} {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

private theorem piece_dist (h : Static74 m ctx L) {p : Fin L.count} {v : Fin n}
    (hv : v ∈ L.piece p) (t : Fin n) :
    ctx.graph.dist v t ≤ ctx.graph.dist (L.rep p) v + ctx.graph.dist (L.rep p) t ∧
      ctx.graph.dist (L.rep p) v ≤ ctx.Δ ∧ ctx.graph.dist (L.rep p) v ≤ L.eP ctx.graph p ∧
      ctx.graph.dist (L.rep p) t ≤ L.eP ctx.graph p ∧ L.eP ctx.graph p ≤ ctx.E := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  have hp : L.pieceOf v = p := (Finset.mem_filter.mp hv).2
  have tri : ctx.graph.dist v t ≤ ctx.graph.dist v (L.rep p) + ctx.graph.dist (L.rep p) t :=
    hc.dist_triangle
  have back : ctx.graph.dist v (L.rep p) = ctx.graph.dist (L.rep p) v := SimpleGraph.dist_comm
  have cl := hclose v
  rw [hp] at cl
  exact ⟨by omega, cl, StaticData74.dist_le_ecc _ _ _, StaticData74.dist_le_ecc _ _ _,
    h.E_eq ▸ L.eP_le_E ctx.graph h.valid.rep_bd p⟩

private theorem mem_largePieces74_iff {p : Fin L.count} :
    p ∈ largePieces74 ctx L ↔ L.Large (ctx.Δ ^ 2) p ∧ L.Retained ctx.graph ctx.Δ p := by
  unfold largePieces74
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem pieceFar74_le (h : Static74 m ctx L) (p : Fin L.count) :
    pieceFar74 ctx L p ≤ ctx.E + ctx.Δ ∧ pieceFar74 ctx L p ≤ 2 * ctx.E := by
  constructor
  · refine Finset.sup_le fun v hv ↦ Finset.sup_le fun t _ ↦ ?_
    have := piece_dist h hv t
    omega
  · refine Finset.sup_le fun v hv ↦ Finset.sup_le fun t _ ↦ ?_
    have := piece_dist h hv t
    omega

private theorem pieceFar74_le_ecc (_h : Static74 m ctx L) (p : Fin L.count) :
    pieceFar74 ctx L p ≤ L.pieceEccMax ctx.graph p :=
  Finset.sup_le fun v hv ↦ Finset.sup_le fun t _ ↦
    (StaticData74.dist_le_ecc ctx.graph v t).trans
      (Finset.le_sup (f := StaticData74.ecc ctx.graph) hv)

private theorem ecc_le_max_far (h : Static74 m ctx L) (p : Fin L.count) :
    L.pieceEccMax ctx.graph p ≤ max ctx.E (pieceFar74 ctx L p) := by
  refine Finset.sup_le fun v hv ↦ Finset.sup_le fun t _ ↦ ?_
  have facts := piece_dist h hv t
  by_cases ht : t ∈ pieceGround74 ctx L p
  · have : ctx.graph.dist v t ≤ pieceFar74 ctx L p :=
      (Finset.le_sup (f := ctx.graph.dist v) ht).trans
        (Finset.le_sup (f := fun v ↦ (pieceGround74 ctx L p).sup (ctx.graph.dist v)) hv)
    omega
  · simp only [pieceGround74, relevantFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at ht
    omega

private theorem delta_pos (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) : 1 ≤ ctx.Δ := by
  have ret : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ := (mem_largePieces74_iff.mp hp).2
  have le := L.eP_le_E ctx.graph h.valid.rep_bd p
  omega

public theorem piece_window_readout (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) :
    (Finset.range ctx.activeRounds).sup (fun j ↦ pieceReadout74 ctx L j p) ≤
        L.pieceEccMax ctx.graph p ∧
      L.pieceEccMax ctx.graph p ≤
        max ctx.E ((Finset.range ctx.activeRounds).sup fun j ↦ pieceReadout74 ctx L j p) := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have eq : (fun j ↦ pieceReadout74 ctx L j p) = fun j ↦
      if ctx.E - 4 * ctx.Δ + j + 1 < pieceFar74 ctx L p then ctx.E - 4 * ctx.Δ + j + 2
      else 0 := funext fun j ↦ pieceReadout74_eq ctx L hc j p
  have far := pieceFar74_le h p
  have win : pieceFar74 ctx L p ≤ ctx.E - 4 * ctx.Δ + ctx.activeRounds := by
    unfold Section74Context.activeRounds windowRounds
    omega
  rw [eq, window_sup_eq _ _ _ win]
  have a := pieceFar74_le_ecc h p
  have b := ecc_le_max_far h p
  have d := delta_pos h hp
  split_ifs with hlt
  · exact ⟨a, b⟩
  · omega

public theorem answerAfter74_readout (h : Static74 m ctx L) :
    answerAfter74 ctx L (max ctx.E (L.smallEccMax ctx.graph ctx.Δ)) ctx.activeRounds =
      max ctx.E (max (L.smallEccMax ctx.graph ctx.Δ) (L.largeEccMax ctx.graph ctx.Δ)) := by
  rw [answerAfter74_eq_sup, roundReadout74_sup_comm]
  apply le_antisymm
  · refine max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      (Finset.sup_le fun p hp ↦ ?_)
    obtain ⟨hL, hR⟩ := mem_largePieces74_iff.mp hp
    have mem : L.pieceEccMax ctx.graph p ≤ L.largeEccMax ctx.graph ctx.Δ :=
      Finset.le_sup (f := L.pieceEccMax ctx.graph) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩)
    have := (piece_window_readout h hp).1
    omega
  · refine max_le (le_max_of_le_left (le_max_left _ _))
      (max_le (le_max_of_le_left (le_max_right _ _)) (Finset.sup_le fun p hp ↦ ?_))
    obtain ⟨-, hL, hR⟩ := Finset.mem_filter.mp hp
    have mem : p ∈ largePieces74 ctx L := mem_largePieces74_iff.mpr ⟨hL, hR⟩
    have le1 := (piece_window_readout h mem).2
    have le2 : (Finset.range ctx.activeRounds).sup (fun j ↦ pieceReadout74 ctx L j p) ≤
        (largePieces74 ctx L).sup fun p ↦
          (Finset.range ctx.activeRounds).sup fun j ↦ pieceReadout74 ctx L j p :=
      Finset.le_sup (f := fun p ↦
        (Finset.range ctx.activeRounds).sup fun j ↦ pieceReadout74 ctx L j p) mem
    omega

public theorem ediam_eq_answerAfter74 (h : Static74 m ctx L) :
    ctx.graph.ediam =
      ((answerAfter74 ctx L (max ctx.E (L.smallEccMax ctx.graph ctx.Δ)) ctx.activeRounds : ℕ) :
        ℕ∞) := by
  rw [answerAfter74_readout h]
  exact h.ediam_eq

public theorem clipRow74_cumulative_eq_pieceRows (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) (j : ℕ) {v : Fin n} (hv : v ∈ L.piece p) :
    clipRow74 ctx L j p (.cumulative ctx.σ) v =
      pieceRows ctx.graph ctx.kind ctx.σ
        (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
        ctx.r0 (fun s ↦ (startTable (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.E ctx.Δ s :
          Set (Fin n))) (j + 1) v := by
  obtain ⟨hc, hclosed, hclose⟩ := h.small_hyps
  have ret : ctx.E < L.eP ctx.graph p + ctx.Δ := h.E_eq ▸ (mem_largePieces74_iff.mp hp).2
  have closed : ∀ s ∈ (L.piece p : Set (Fin n)), s ∉ (L.bd : Set (Fin n)) →
      ∀ w, (thresholdGraph ctx.point 1).Adj s w → w ∈ (L.piece p : Set (Fin n)) := by
    intro s hs hb w hw
    have e := hclosed s hb w hw
    have hs' : L.pieceOf s = p := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans hs'⟩
  have close : ∀ s ∈ (L.piece p : Set (Fin n)),
      (thresholdGraph ctx.point 1).dist (L.rep p) s ≤ ctx.Δ := by
    intro s hs
    have hs' : L.pieceOf s = p := (Finset.mem_filter.mp hs).2
    have := hclose s
    rwa [hs'] at this
  have key := (Section74Context.ofPoints_pieceRows_roundRows ctx.point ctx.E ctx.Δ hc
    (L.piece p : Set (Fin n)) (L.bd : Set (Fin n)) closed close ret j v hv).2
  rw [← h.paper, ← h.kind_eq, ← h.sigma_eq] at key
  rw [clipRow74, pieceGround74, relevantFinset_coe]
  exact key.symm

end Static74

public theorem exactDiameter_eq_answerAfter74 {w : ℕ} {m : Mem w} {n : ℕ}
    (point : UDG.Spec.Input n) (E Δ : ℕ) {L : StaticData74 n}
    (h : Static74 m (Section74Context.ofInput point E Δ) L) :
    UDG.Spec.exactDiameter point =
      ((answerAfter74 (Section74Context.ofInput point E Δ) L
        (max E (L.smallEccMax (Section74Context.ofInput point E Δ).graph Δ))
        (windowRounds E Δ) : ℕ) : ℕ∞) := by
  have g : UDG.Spec.exactDiameter point = (Section74Context.ofInput point E Δ).graph.ediam := by
    rw [Section74Context.ofInput_graph]
    rfl
  rw [g]
  exact h.ediam_eq_answerAfter74

#print axioms radius_toNat74
#print axioms clipRow74_cumulative_eq
#print axioms clipRow74_ne_iff
#print axioms pieceReadout74_eq
#print axioms window_sup_eq
#print axioms answerAfter74_eq_sup
#print axioms roundReadout74_sup_comm
#print axioms Static74.piece_window_readout
#print axioms Static74.answerAfter74_readout
#print axioms Static74.ediam_eq_answerAfter74
#print axioms Static74.clipRow74_cumulative_eq_pieceRows
#print axioms exactDiameter_eq_answerAfter74

end BaselineAudit
