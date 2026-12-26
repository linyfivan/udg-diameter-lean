module

public import Round74SpecAudit
public import Section74RoundHandoffAudit

namespace BaselineAudit

private theorem filter_finRange_eq_singleton {m : ℕ} (p : Fin m → Bool) (a : Fin m)
    (hp : ∀ s, p s = true ↔ s = a) : (List.finRange m).filter p = [a] := by
  have hnd : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
  have hmem : ∀ x, x ∈ (List.finRange m).filter p ↔ x = a := by
    intro x
    simp [hp]
  generalize (List.finRange m).filter p = l at hnd hmem
  match l, hnd, hmem with
  | [], _, hmem =>
    have := (hmem a).mpr rfl
    simp at this
  | b :: t, hnd, hmem =>
    have hb : b = a := (hmem b).mp (List.mem_cons_self ..)
    have ht : t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have hxa : x = a := (hmem x).mp (List.mem_cons_of_mem _ hx)
      have hxb : x = b := hxa.trans hb.symm
      exact (List.nodup_cons.mp hnd).1 (hxb ▸ hx)
    rw [hb, ht]

public theorem viewSlots74_previousFull (σ : ℕ) :
    viewSlots74 σ .previousFull = [⟨0, by omega⟩] := by
  unfold viewSlots74
  apply filter_finRange_eq_singleton
  intro s
  simp only [RoundPathView.families, Finset.mem_singleton, decide_eq_true_eq]
  have h0 : slotFamily σ ⟨0, by omega⟩ = .previousFull := by simp [slotFamily]
  constructor
  · intro h
    exact slotFamily_injective σ (h.trans h0.symm)
  · rintro rfl
    exact h0

public theorem viewSlots74_cumulative_last {σ : ℕ} (positive : 0 < σ) :
    viewSlots74 σ (.cumulative σ) = [Fin.last (2 * σ)] := by
  unfold viewSlots74
  apply filter_finRange_eq_singleton
  intro s
  simp only [RoundPathView.families, Finset.mem_singleton, decide_eq_true_eq]
  constructor
  · intro h
    exact slotFamily_injective σ (h.trans (slotFamily_last positive).symm)
  · rintro rfl
    exact slotFamily_last positive

private theorem radius_pos {n : ℕ} (ctx : Section74Context n) (j : ℕ) : 0 < ctx.radius j := by
  have := (ctx.r0_spec).2.1
  unfold Section74Context.radius
  omega

public theorem view74Blocks_handoff {n : ℕ} (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds)
    (succ : (j' : ℕ) = j + 1) :
    view74Blocks ctx j' raw [⟨0, by omega⟩] = view74Blocks ctx j raw [Fin.last (2 * ctx.σ)] := by
  obtain ⟨j', lt⟩ := j'
  simp only at succ
  subst succ
  simp only [view74Blocks, List.map_cons, List.map_nil, familyIdx, List.map_map]
  have draws : (fun c : Fin n ↦ view74Draw ctx ⟨(j : ℕ) + 1, by omega⟩ raw
        (finProdFinEquiv (⟨0, by omega⟩, c))) =
      fun c ↦ view74Draw ctx j raw (finProdFinEquiv (Fin.last (2 * ctx.σ), c)) := by
    funext c
    exact congrArg raw (roundTableIndex_shared ctx.sigmaPos (j : ℕ) (by omega) c)
  have rows : (ctx.rowMatrix ((j : ℕ) + 1) ∘ fun c : Fin n ↦
        (finProdFinEquiv (⟨0, by omega⟩, c) : Fin ((2 * ctx.σ + 1) * n))) =
      ctx.rowMatrix j ∘ fun c : Fin n ↦ finProdFinEquiv (Fin.last (2 * ctx.σ), c) := by
    funext c x
    have mem : (finProdFinEquiv (⟨0, by omega⟩, c) : Fin ((2 * ctx.σ + 1) * n)) ∈
        viewRows (roundTag ctx.σ n) .previousFull :=
      mem_viewRows_previousFull_iff.mpr (by simp)
    have h := roundBallBit_handoff ctx.graph ctx.kind ctx.sigmaPos ctx.cover
      (radius_pos ctx j) (fun c ↦ c) mem x
    have hr : ctx.radius ((j : ℕ) + 1) = ctx.radius j + 1 := by
      unfold Section74Context.radius
      push_cast
      ring
    have hh : handoffRow ctx.σ n (finProdFinEquiv (⟨0, by omega⟩, c)) =
        finProdFinEquiv (Fin.last (2 * ctx.σ), c) := by
      simp [handoffRow]
    simp only [Function.comp_apply, Section74Context.rowMatrix, Section74Context.tag,
      Section74Context.center, hr]
    rw [h, hh]
  rw [draws, rows]

public theorem viewKey74_handoff {n : ℕ} (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds)
    (succ : (j' : ℕ) = j + 1) :
    viewKey74 ctx j' raw .previousFull = viewKey74 ctx j raw (.cumulative ctx.σ) := by
  unfold viewKey74
  rw [viewSlots74_previousFull, viewSlots74_cumulative_last ctx.sigmaPos,
    view74Blocks_handoff ctx raw j j' succ]

private theorem stableOrder74_congr {n : ℕ} {k₁ k₂ : ℕ → ℕ} (same : k₁ = k₂) :
    (Classical.choose_spec (exists_isStableOrder74 k₁ n)).equiv.symm =
      (Classical.choose_spec (exists_isStableOrder74 k₂ n)).equiv.symm := by
  subst same
  rfl

public theorem round74HandoffOrder : Round74HandoffOrderSpec := by
  intro n ctx raw j j' succ
  unfold viewOrder74
  exact stableOrder74_congr (viewKey74_handoff ctx raw j j' succ)

#print axioms viewSlots74_previousFull
#print axioms viewSlots74_cumulative_last
#print axioms view74Blocks_handoff
#print axioms viewKey74_handoff
#print axioms round74HandoffOrder

end BaselineAudit
