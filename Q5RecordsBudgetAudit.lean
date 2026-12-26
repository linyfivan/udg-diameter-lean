module

public import Global74RoundCostAudit

namespace BaselineAudit

open scoped BigOperators

section runs
variable {n : ℕ}

private theorem q5_start_between (g : Fin n → Bool) (b : ℕ)
    (edge : b = 0 ∨ ∃ z : Fin n, z.val + 1 = b ∧ g z = false) :
    ∀ d : ℕ, ∀ y : Fin n, y.val = b + d → g y = true →
      ∃ w ∈ runStartPositions g, b ≤ w.val ∧ w.val ≤ y.val := by
  intro d
  induction d with
  | zero =>
    intro y hy gy
    refine ⟨y, ?_, by omega, le_rfl⟩
    simp only [runStartPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨gy, ?_⟩
    rcases edge with h | ⟨z, hz, gz⟩
    · left; omega
    · right
      have e : previousPosition y = z := Fin.ext (by
        show y.val - 1 = z.val
        omega)
      rw [e]; exact gz
  | succ d ih =>
    intro y hy gy
    cases hp : g (previousPosition y) with
    | false =>
      refine ⟨y, ?_, by omega, le_rfl⟩
      simp only [runStartPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨gy, Or.inr hp⟩
    | true =>
      have hv : (previousPosition y).val = b + d := by
        show y.val - 1 = b + d
        omega
      obtain ⟨w, hw, lo, hi⟩ := ih (previousPosition y) hv hp
      refine ⟨w, hw, lo, ?_⟩
      have : (previousPosition y).val = y.val - 1 := rfl
      omega

public theorem q5_runStarts_le_of_strictMono {K : ℕ} (e : Fin K → Fin n) (mono : StrictMono e)
    (g : Fin n → Bool) :
    (runStartPositions (fun q ↦ g (e q))).card ≤ (runStartPositions g).card := by
  classical
  set S := runStartPositions (fun q ↦ g (e q)) with hS
  have hsome : ∀ q ∈ S, ((runStartPositions g).filter (fun w ↦ w ≤ e q)).Nonempty := by
    intro q hq
    have gq : g (e q) = true := by
      simp only [hS, runStartPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq.1
    obtain ⟨w, hw, -, hle⟩ := q5_start_between g 0 (Or.inl rfl) (e q).val (e q) (by omega) gq
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, Fin.le_def.mpr hle⟩⟩
  let ψ : Fin K → Fin n := fun q ↦
    if h : q ∈ S then ((runStartPositions g).filter (fun w ↦ w ≤ e q)).max' (hsome q h)
    else e q
  have ψ_le : ∀ q (h : q ∈ S), ψ q ≤ e q := by
    intro q h
    simp only [ψ, h, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem
      ((runStartPositions g).filter (fun w ↦ w ≤ e q)) (hsome q h))).2
  have key : ∀ q1 ∈ S, ∀ q2 ∈ S, q1 < q2 → ψ q1 < ψ q2 := by
    intro q1 h1 q2 h2 lt
    have m2 := h2
    simp only [hS, runStartPositions, Finset.mem_filter, Finset.mem_univ, true_and] at m2
    have pos : q2.val ≠ 0 := by have := Fin.lt_def.mp lt; omega
    have clear : g (e (previousPosition q2)) = false := m2.2.resolve_left pos
    have pv : (previousPosition q2).val = q2.val - 1 := rfl
    have q1le : q1 ≤ previousPosition q2 :=
      Fin.le_def.mpr (by have := Fin.lt_def.mp lt; omega)
    have plt : previousPosition q2 < q2 := Fin.lt_def.mpr (by omega)
    have e1 : e q1 ≤ e (previousPosition q2) := mono.monotone q1le
    have e2 : e (previousPosition q2) < e q2 := mono plt
    obtain ⟨w, hw, lo, hi⟩ := q5_start_between g ((e (previousPosition q2)).val + 1)
      (Or.inr ⟨_, rfl, clear⟩) ((e q2).val - ((e (previousPosition q2)).val + 1)) (e q2)
      (by have := Fin.lt_def.mp e2; omega) m2.1
    have wle : w ≤ ψ q2 := by
      simp only [ψ, h2, ↓reduceDIte]
      exact Finset.le_max' ((runStartPositions g).filter (fun w ↦ w ≤ e q2)) w
        (Finset.mem_filter.mpr ⟨hw, Fin.le_def.mpr hi⟩)
    have a := Fin.le_def.mp (ψ_le q1 h1)
    have b := Fin.le_def.mp e1
    have c := Fin.le_def.mp wle
    exact Fin.lt_def.mpr (by omega)
  apply Finset.card_le_card_of_injOn ψ
  · intro q hq
    have h : q ∈ S := hq
    simp only [ψ, h, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem
      ((runStartPositions g).filter (fun w ↦ w ≤ e q)) (hsome q h))).1
  · intro q1 h1 q2 h2 heq
    rcases lt_trichotomy q1 q2 with h | h | h
    · exact absurd heq (key q1 h1 q2 h2 h).ne
    · exact h
    · exact absurd heq.symm (key q2 h2 q1 h1 h).ne

public theorem q5_length_le_runStarts {K : ℕ} {row : List (ℕ × ℕ)} (canon : CanonicalRuns row)
    (stops : ∀ r ∈ row, r.2 ≤ K) : row.length ≤ (runStartPositions (rowBits74 K row)).card := by
  classical
  have nodup : row.Nodup :=
    canon.2.imp_of_mem (fun {a b} ha _ h e ↦ by subst e; have := canon.1 a ha; omega)
  have injFst : Set.InjOn Prod.fst (↑row.toFinset : Set (ℕ × ℕ)) := by
    intro a ha b hb e
    have ha' : a ∈ row := List.mem_toFinset.mp ha
    have hb' : b ∈ row := List.mem_toFinset.mp hb
    by_contra hne
    have pa := canon.1 a ha'
    have pb := canon.1 b hb'
    have e' : a.1 = b.1 := e
    rcases rc74_separated canon.2 a ha' b hb' hne with h | h <;> omega
  have sub : row.toFinset.image Prod.fst ⊆ (runStartPositions (rowBits74 K row)).image Fin.val := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr' : r ∈ row := List.mem_toFinset.mp hr
    obtain ⟨h, bit, prev⟩ := rc74_run_start canon stops hr'
    refine Finset.mem_image.mpr ⟨⟨r.1, h⟩, ?_, rfl⟩
    simp only [runStartPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨bit, ?_⟩
    by_cases z : r.1 = 0
    · exact Or.inl z
    · exact Or.inr (prev _ (by show r.1 - 1 + 1 = r.1; omega))
  calc row.length = row.toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ = (row.toFinset.image Prod.fst).card := (Finset.card_image_of_injOn injFst).symm
    _ ≤ ((runStartPositions (rowBits74 K row)).image Fin.val).card := Finset.card_le_card sub
    _ = (runStartPositions (rowBits74 K row)).card :=
        Finset.card_image_of_injective _ Fin.val_injective

public theorem q5_rowBits_localRuns (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    {X : Set (Fin n)} {runs : List (ℕ × ℕ)} (rep : LocalRuns order ground X runs)
    (q : Fin ground.card) :
    rowBits74 ground.card runs q = true ↔ restrictAt order ground q ∈ X := by
  rw [rep]
  simp only [rowBits74, decide_eq_true_eq, Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage,
    runSet, Set.mem_ofPred_eq, restrictAt_mem order ground q, true_and,
    localRank_restrictAt order ground q]

public theorem q5_localRuns_length_le (pos : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (bit : Fin n → Bool) {X : Set (Fin n)} {runs : List (ℕ × ℕ)} (canon : CanonicalRuns runs)
    (stops : ∀ r ∈ runs, r.2 ≤ ground.card) (rep : LocalRuns pos.symm ground X runs)
    (hX : ∀ x ∈ ground, x ∈ X ↔ bit x = true) :
    runs.length ≤ (runStartPositions (fun x ↦ bit (pos x))).card := by
  refine le_trans (q5_length_le_runStarts canon stops) ?_
  have bits : rowBits74 ground.card runs =
      fun q ↦ (fun x ↦ bit (pos x)) (pos.symm (restrictAt pos.symm ground q)) := by
    funext q
    simp only [Equiv.apply_symm_apply]
    rw [Bool.eq_iff_iff, q5_rowBits_localRuns pos.symm ground rep q]
    exact hX _ (restrictAt_mem pos.symm ground q)
  rw [bits]
  exact q5_runStarts_le_of_strictMono _ (restrictAt_strictMono pos.symm ground)
    (fun x ↦ bit (pos x))

#print axioms q5_runStarts_le_of_strictMono
#print axioms q5_length_le_runStarts
#print axioms q5_rowBits_localRuns
#print axioms q5_localRuns_length_le

end runs

section budget
variable {n : ℕ}

@[expose] public def q5GlobalTyped74 (ctx : Section74Context n) (j t : ℕ) (s : Fin n) :
    Set (Fin n) :=
  roundBallRow ctx.graph ctx.kind (ctx.radius j) (.typed t) s

@[expose] public def q5TypedRow74 (ctx : Section74Context n) (L : StaticData74 n)
    (prev : Fin L.count → Fin n → Set (Fin n)) (t : ℕ) (p : Fin L.count) (s : Fin n) :
    Set (Fin n) :=
  pieceTyped ctx.graph ctx.kind (prev p) t s ∩ ↑(pieceGround74 ctx L p)

@[expose] public def q5OutRunsOf74 (L : StaticData74 n)
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (i : ℕ) (p : Fin L.count) : ℕ :=
  ∑ s ∈ L.piece p \ L.bd, (out i p s).length

private theorem q5_slot_typed {σ i : ℕ} (hi : i < σ) :
    slotFamily σ ⟨i + 1, by omega⟩ = .typed (i + 1) := by
  simp [slotFamily, show i + 1 ≤ σ by omega]

private theorem q5_typed_index (ctx : Section74Context n) (j : ℕ) {i : ℕ} (hi : i < ctx.σ)
    (s : Fin n) (x : Fin n) :
    ctx.rowMatrix j (finProdFinEquiv (⟨i + 1, by omega⟩, s)) x = true ↔
      x ∈ q5GlobalTyped74 ctx j (i + 1) s := by
  simp only [Section74Context.rowMatrix, roundBallBit, decide_eq_true_eq, q5GlobalTyped74]
  simp only [Section74Context.tag, Section74Context.center, roundTag_local, roundCenter_local,
    q5_slot_typed hi]

public theorem q5GlobalRuns_le_roundLegBudgetSum (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) (own : RoundPathView → Fin n ≃ Fin n)
    (respects : ∀ view ∈ roundViews ctx.σ, Respects (viewSample ctx.tag draw view)
      (fun i x ↦ ctx.rowMatrix j i (own view x)))
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out i p s) ∧ ∀ x ∈ out i p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (own (.search (i + 1))).symm (pieceGround74 ctx L p)
        (q5GlobalTyped74 ctx j (i + 1) s ∩ ↑(pieceGround74 ctx L p)) (out i p s)) :
    ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p).sum ≤
      roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  classical
  set row := ctx.rowMatrix j
  have per : ∀ i ∈ List.range ctx.σ,
      ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p ≤
        orderRunCount row (viewRows ctx.tag (.search (i + 1))) (own (.search (i + 1))) := by
    intro i hiL
    have hi : i < ctx.σ := List.mem_range.mp hiL
    set pos := own (.search (i + 1))
    let idx : Fin n → Fin ((2 * ctx.σ + 1) * n) := fun s ↦ finProdFinEquiv (⟨i + 1, by omega⟩, s)
    let c : Fin n → ℕ := fun s ↦ (runStartPositions (fun x ↦ row (idx s) (pos x))).card
    have local_le : ∀ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p ≤
        ∑ s ∈ L.piece p, c s := by
      intro p hp
      unfold q5OutRunsOf74
      refine le_trans (Finset.sum_le_sum fun s hs ↦ ?_)
        (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      obtain ⟨cn, st⟩ := canon i hiL p hp s hs
      refine q5_localRuns_length_le pos (pieceGround74 ctx L p) (row (idx s)) cn st
        (rep i hiL p hp s hs) ?_
      intro x hx
      rw [q5_typed_index ctx j hi s x]
      simp only [Set.mem_inter_iff, Finset.mem_coe, hx, and_true]
    have idx_inj : Function.Injective idx := by
      intro a b e
      have := congrArg Prod.snd (finProdFinEquiv.injective e)
      exact this
    calc ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p
        ≤ ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p, c s := Finset.sum_le_sum local_le
      _ ≤ ∑ p, ∑ s ∈ L.piece p, c s :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ s, c s := Finset.sum_fiberwise Finset.univ L.pieceOf c
      _ = ∑ k ∈ Finset.univ.image idx,
            (runStartPositions (fun x ↦ row k (pos x))).card :=
          by rw [Finset.sum_image idx_inj.injOn]
      _ ≤ orderRunCount row (viewRows ctx.tag (.search (i + 1))) pos := by
          unfold orderRunCount
          refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hk
          simp [viewRows, RoundPathView.families, Section74Context.tag, idx, q5_slot_typed hi]
  have total := searchAuxiliary_records_le_roundLegBudgetSum ctx.point ctx.kind (ctx.radius j)
    ctx.tag ctx.center draw ctx.σ own respects
  refine le_trans (List.sum_le_sum fun i hi ↦ (per i hi).trans (Nat.le_add_right _ _)) total

public theorem q5TypedRuns_le_roundLegBudgetSum (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (j : ℕ) (draw : Fin ((2 * ctx.σ + 1) * n) → Bool)
    (own : RoundPathView → Fin n ≃ Fin n)
    (respects : ∀ view ∈ roundViews ctx.σ, Respects (viewSample ctx.tag draw view)
      (fun i x ↦ ctx.rowMatrix j i (own view x)))
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out i p s) ∧ ∀ x ∈ out i p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (own (.search (i + 1))).symm (pieceGround74 ctx L p)
        (q5TypedRow74 ctx L prev (i + 1) p s) (out i p s)) :
    ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p).sum ≤
      roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  refine q5GlobalRuns_le_roundLegBudgetSum ctx L j draw own respects out canon ?_
  intro i hi p hp s hs
  have row := rep i hi p hp s hs
  obtain ⟨sP, sbd⟩ := Finset.mem_sdiff.mp hs
  have eq : q5TypedRow74 ctx L prev (i + 1) p s =
      q5GlobalTyped74 ctx j (i + 1) s ∩ ↑(pieceGround74 ctx L p) := by
    unfold q5TypedRow74 q5GlobalTyped74
    rw [pieceTyped_eq ctx.graph ctx.kind (↑(pieceGround74 ctx L p)) (s := s)
      (r := ctx.radius j) (fun w hw ↦ stored p hp w ?_) (i + 1), Set.inter_assoc, Set.inter_self]
    rcases hw with rfl | adj
    · exact sP
    · have same := hL.closed s sbd w adj
      have ps : L.pieceOf s = p := L.mem_piece.mp sP
      exact L.mem_piece.mpr (same.trans ps)
  rw [eq] at row
  exact row

public theorem RoundRun74.q5OutRuns_le_of_typed {ctx : Section74Context n} {L : StaticData74 n}
    {j : ℕ} {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} (r : RoundRun74 ctx L j draw)
    (hL : L.Valid ctx.point ctx.Δ) (own : RoundPathView → Fin n ≃ Fin n)
    (respects : ∀ view ∈ roundViews ctx.σ, Respects (viewSample ctx.tag draw view)
      (fun i x ↦ ctx.rowMatrix j i (own view x)))
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out i p s) ∧ ∀ x ∈ out i p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (own (.search (i + 1))).symm (pieceGround74 ctx L p)
        (q5TypedRow74 ctx L prev (i + 1) p s) (out i p s))
    (outRuns : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L,
      r.q5OutRuns i p = q5OutRunsOf74 L out i p) :
    ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, r.q5OutRuns i p).sum ≤
      roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  have same : ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, r.q5OutRuns i p) =
      ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out i p) :=
    List.map_congr_left fun i hi ↦ Finset.sum_congr rfl fun p hp ↦ outRuns i hi p hp
  rw [same]
  exact q5TypedRuns_le_roundLegBudgetSum ctx L hL j draw own respects prev stored out canon rep

#print axioms q5GlobalRuns_le_roundLegBudgetSum
#print axioms q5TypedRuns_le_roundLegBudgetSum
#print axioms RoundRun74.q5OutRuns_le_of_typed

end budget

end BaselineAudit
