module

public import BeyondImp035RoundSpecAudit
public import Ecc74ReadoutAudit
import all BaselineSpec

namespace BeyondImp035Readout

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035RoundSpec

section readout
variable {n : ℕ}

public theorem answerAfter35_eq_sup (ctx : Section74Context n) (L : StaticData74 n)
    (ans0 J : ℕ) :
    answerAfter35 ctx L ans0 J = max ans0 ((Finset.range J).sup (roundReadout35 ctx L)) := by
  induction J with
  | zero => simp [answerAfter35]
  | succ J ih =>
    rw [answerAfter35, ih, Finset.range_add_one, Finset.sup_insert]
    omega

public theorem roundReadout35_sup_comm (ctx : Section74Context n) (L : StaticData74 n) (W : ℕ) :
    (Finset.range W).sup (roundReadout35 ctx L) =
      (selected35 ctx L).sup fun p ↦ (Finset.range W).sup fun j ↦ pieceReadout74 ctx L j p := by
  unfold roundReadout35
  exact Finset.sup_comm _ _ _

end readout

section static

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

private theorem delta_pos35 (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ selected35 ctx L) : 1 ≤ ctx.Δ := by
  have ret : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ := (mem_selected35_iff.mp hp).2
  have le := L.eP_le_E ctx.graph h.valid.rep_bd p
  omega

public theorem piece_window_readout35 (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ selected35 ctx L) :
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
  have d := delta_pos35 h hp
  split_ifs with hlt
  · exact ⟨a, b⟩
  · omega

public theorem answerAfter35_readout (h : Static74 m ctx L) :
    answerAfter35 ctx L (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ctx.activeRounds =
      max ctx.E (max (smallEccMax35 L ctx.graph ctx.Δ) (largeEccMax35 ctx L)) := by
  rw [answerAfter35_eq_sup, roundReadout35_sup_comm]
  apply le_antisymm
  · refine max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
      (Finset.sup_le fun p hp ↦ ?_)
    have mem : L.pieceEccMax ctx.graph p ≤ largeEccMax35 ctx L :=
      Finset.le_sup (f := L.pieceEccMax ctx.graph) hp
    have := (piece_window_readout35 h hp).1
    omega
  · refine max_le (le_max_of_le_left (le_max_left _ _))
      (max_le (le_max_of_le_left (le_max_right _ _)) (Finset.sup_le fun p hp ↦ ?_))
    have mem : p ∈ selected35 ctx L := hp
    have le1 := (piece_window_readout35 h mem).2
    have le2 : (Finset.range ctx.activeRounds).sup (fun j ↦ pieceReadout74 ctx L j p) ≤
        (selected35 ctx L).sup fun p ↦
          (Finset.range ctx.activeRounds).sup fun j ↦ pieceReadout74 ctx L j p :=
      Finset.le_sup (f := fun p ↦
        (Finset.range ctx.activeRounds).sup fun j ↦ pieceReadout74 ctx L j p) mem
    omega

public theorem ediam_eq_answerAfter35 (h : Static74 m ctx L) :
    ctx.graph.ediam =
      ((answerAfter35 ctx L (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ctx.activeRounds : ℕ) :
        ℕ∞) := by
  rw [answerAfter35_readout h]
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  exact h.E_eq ▸ ediam_eq35 ctx L hc hclose

public theorem clipRow74_cumulative_eq_pieceRows35 (h : Static74 m ctx L) {p : Fin L.count}
    (hp : p ∈ selected35 ctx L) (j : ℕ) {v : Fin n} (hv : v ∈ L.piece p) :
    clipRow74 ctx L j p (.cumulative ctx.σ) v =
      pieceRows ctx.graph ctx.kind ctx.σ
        (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
        ctx.r0 (fun s ↦ (startTable (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.E ctx.Δ s :
          Set (Fin n))) (j + 1) v := by
  obtain ⟨hc, hclosed, hclose⟩ := h.small_hyps
  have ret : ctx.E < L.eP ctx.graph p + ctx.Δ := h.E_eq ▸ (mem_selected35_iff.mp hp).2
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

end static

public theorem exactDiameter_eq_answerAfter35 {w : ℕ} {m : Mem w} {n : ℕ}
    (point : UDG.Spec.Input n) (E Δ : ℕ) {L : StaticData74 n}
    (h : Static74 m (Section74Context.ofInput point E Δ) L) :
    UDG.Spec.exactDiameter point =
      ((answerAfter35 (Section74Context.ofInput point E Δ) L
        (max E (smallEccMax35 L (Section74Context.ofInput point E Δ).graph Δ))
        (windowRounds E Δ) : ℕ) : ℕ∞) := by
  have g : UDG.Spec.exactDiameter point = (Section74Context.ofInput point E Δ).graph.ediam := by
    rw [Section74Context.ofInput_graph]
    rfl
  rw [g]
  exact ediam_eq_answerAfter35 h

end BeyondImp035Readout

#print axioms BeyondImp035Readout.answerAfter35_eq_sup
#print axioms BeyondImp035Readout.roundReadout35_sup_comm
#print axioms BeyondImp035Readout.piece_window_readout35
#print axioms BeyondImp035Readout.answerAfter35_readout
#print axioms BeyondImp035Readout.ediam_eq_answerAfter35
#print axioms BeyondImp035Readout.clipRow74_cumulative_eq_pieceRows35
#print axioms BeyondImp035Readout.exactDiameter_eq_answerAfter35
