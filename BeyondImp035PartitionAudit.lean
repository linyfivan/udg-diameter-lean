module

public import Global74RoundCostAudit
public import Small74LogicAudit

namespace BeyondImp035Partition

open BaselineAudit UDG.Ram

variable {n : ℕ}

@[expose] public def Large35 (L : StaticData74 n) (D : ℕ) (p : Fin L.count) : Prop :=
  D ^ 2 ≤ (L.piece p).card ∨ D ≤ L.pieceBdCount p

@[expose] public def Small35 (L : StaticData74 n) (D : ℕ) (p : Fin L.count) : Prop :=
  (L.piece p).card < D ^ 2 ∧ L.pieceBdCount p < D

public instance (L : StaticData74 n) (D : ℕ) : DecidablePred (Large35 L D) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

public instance (L : StaticData74 n) (D : ℕ) : DecidablePred (Small35 L D) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

@[expose] public noncomputable def selected35 (ctx : Section74Context n) (L : StaticData74 n) :
    Finset (Fin L.count) :=
  open Classical in
  Finset.univ.filter fun p ↦ Large35 L ctx.Δ p ∧ L.Retained ctx.graph ctx.Δ p

public theorem small35_iff_not_large35 (L : StaticData74 n) (D : ℕ) (p : Fin L.count) :
    Small35 L D p ↔ ¬ Large35 L D p := by
  unfold Small35 Large35
  omega

public theorem mem_selected35_iff {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} :
    p ∈ selected35 ctx L ↔ Large35 L ctx.Δ p ∧ L.Retained ctx.graph ctx.Δ p := by
  unfold selected35
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

public theorem largePieces74_subset_selected35 (ctx : Section74Context n) (L : StaticData74 n) :
    largePieces74 ctx L ⊆ selected35 ctx L := by
  intro p hp
  unfold largePieces74 at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact mem_selected35_iff.mpr ⟨Or.inl hp.1, hp.2⟩

public theorem large35_sq_le {L : StaticData74 n} {D : ℕ} {p : Fin L.count}
    (h : Large35 L D p) : D ^ 2 ≤ (L.piece p).card + D * L.pieceBdCount p := by
  rcases h with h | h
  · omega
  · have : D * D ≤ D * L.pieceBdCount p := Nat.mul_le_mul_left D h
    rw [sq]
    omega

public theorem large35_delta_le_card {L : StaticData74 n} {D : ℕ} {p : Fin L.count}
    (inj : Function.Injective L.bdAt) (h : Large35 L D p) : D ≤ (L.piece p).card := by
  rcases h with h | h
  · exact (Nat.le_self_pow (by norm_num) D).trans h
  · exact h.trans ((L.pieceBdCount_eq p).symm ▸ L.card_pieceBd_le inj p)

public theorem large35_delta_le_n {L : StaticData74 n} {D : ℕ} {p : Fin L.count}
    (inj : Function.Injective L.bdAt) (h : Large35 L D p) : D ≤ n :=
  (large35_delta_le_card inj h).trans ((Finset.card_le_univ _).trans (by simp))

public theorem selected35_delta_le_n {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (inj : Function.Injective L.bdAt) (hp : p ∈ selected35 ctx L) :
    ctx.Δ ≤ n :=
  large35_delta_le_n inj (mem_selected35_iff.mp hp).1

public theorem large35_card_mul_sq_le (L : StaticData74 n) (D : ℕ) :
    (open Classical in (Finset.univ.filter fun p ↦ Large35 L D p).card) * D ^ 2 ≤
      n + D * L.B := by
  classical
  calc (Finset.univ.filter fun p ↦ Large35 L D p).card * D ^ 2
      = ∑ p ∈ Finset.univ.filter (fun p ↦ Large35 L D p), D ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ Large35 L D p),
          ((L.piece p).card + D * L.pieceBdCount p) :=
        Finset.sum_le_sum fun p hp ↦ large35_sq_le (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p, ((L.piece p).card + D * L.pieceBdCount p) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n + D * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, L.sum_card_piece]
        simp only [StaticData74.pieceBdCount_eq]
        rw [L.sum_card_pieceBd]

public theorem selected35_card_mul_sq_le (ctx : Section74Context n) (L : StaticData74 n) :
    (selected35 ctx L).card * ctx.Δ ^ 2 ≤ n + ctx.Δ * L.B := by
  classical
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (large35_card_mul_sq_le L ctx.Δ)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (mem_selected35_iff.mp hp).1

public theorem selected35_ground_sum_mul_sq_le (ctx : Section74Context n)
    (L : StaticData74 n) :
    (∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card) * ctx.Δ ^ 2 ≤
      n * (n + ctx.Δ * L.B) := by
  have hs : ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card ≤
      (selected35 ctx L).card * n := by
    calc ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card
        ≤ ∑ _p ∈ selected35 ctx L, n :=
          Finset.sum_le_sum fun p _ ↦ (Finset.card_le_univ _).trans (by simp)
      _ = (selected35 ctx L).card * n := by rw [Finset.sum_const, smul_eq_mul]
  calc (∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card) * ctx.Δ ^ 2
      ≤ (selected35 ctx L).card * n * ctx.Δ ^ 2 := Nat.mul_le_mul_right _ hs
    _ = n * ((selected35 ctx L).card * ctx.Δ ^ 2) := by ring
    _ ≤ n * (n + ctx.Δ * L.B) := Nat.mul_le_mul_left _ (selected35_card_mul_sq_le ctx L)

public theorem pieceFlags_le_three (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) : L.pieceFlags ctx p ≤ 3 := by
  unfold StaticData74.pieceFlags
  split_ifs <;> omega

public theorem small35_iff_flag (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) :
    Small35 L ctx.Δ p ↔ L.pieceFlags ctx p % 2 = 0 ∧ L.pieceBdCount p < ctx.Δ := by
  unfold Small35 StaticData74.pieceFlags
  by_cases a : ctx.Δ ^ 2 ≤ (L.piece p).card <;>
    by_cases b : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ <;> simp [a, b] <;> omega

public theorem mem_selected35_iff_flag (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) :
    p ∈ selected35 ctx L ↔
      3 - (if ctx.Δ ≤ L.pieceBdCount p then 1 else 0) ≤ L.pieceFlags ctx p := by
  rw [mem_selected35_iff]
  unfold Large35 StaticData74.Retained StaticData74.pieceFlags
  by_cases a : ctx.Δ ^ 2 ≤ (L.piece p).card <;>
    by_cases b : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ <;>
    by_cases c : ctx.Δ ≤ L.pieceBdCount p <;> simp [a, b, c]

@[expose] public noncomputable def smallEccMax35 (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (D : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun p ↦ Small35 L D p).sup (L.pieceEccMax G)

@[expose] public noncomputable def largeEccMax35 (ctx : Section74Context n)
    (L : StaticData74 n) : ℕ :=
  (selected35 ctx L).sup (L.pieceEccMax ctx.graph)

public theorem sup_ecc_eq35 (ctx : Section74Context n) (L : StaticData74 n)
    (hc : ctx.graph.Connected)
    (hclose : ∀ s, ctx.graph.dist (L.rep (L.pieceOf s)) s ≤ ctx.Δ) :
    Finset.univ.sup (StaticData74.ecc ctx.graph) =
      max (L.E ctx.graph) (max (smallEccMax35 L ctx.graph ctx.Δ) (largeEccMax35 ctx L)) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    have hv : v ∈ L.piece (L.pieceOf v) := (L.mem_piece).mpr rfl
    have h1 : StaticData74.ecc ctx.graph v ≤ L.pieceEccMax ctx.graph (L.pieceOf v) :=
      Finset.le_sup (f := StaticData74.ecc ctx.graph) hv
    by_cases hl : Large35 L ctx.Δ (L.pieceOf v)
    · by_cases hr : L.Retained ctx.graph ctx.Δ (L.pieceOf v)
      · have h2 : L.pieceEccMax ctx.graph (L.pieceOf v) ≤ largeEccMax35 ctx L :=
          Finset.le_sup (f := L.pieceEccMax ctx.graph) (mem_selected35_iff.mpr ⟨hl, hr⟩)
        omega
      · have : StaticData74.ecc ctx.graph v ≤ L.eP ctx.graph (L.pieceOf v) + ctx.Δ := by
          refine Finset.sup_le fun t _ ↦ ?_
          have tri := hc.dist_triangle (u := v) (v := L.rep (L.pieceOf v)) (w := t)
          rw [SimpleGraph.dist_comm (u := v) (v := L.rep (L.pieceOf v))] at tri
          have c1 := hclose v
          have c2 := StaticData74.dist_le_ecc ctx.graph (L.rep (L.pieceOf v)) t
          unfold StaticData74.eP
          omega
        unfold StaticData74.Retained at hr
        omega
    · have hs : Small35 L ctx.Δ (L.pieceOf v) := (small35_iff_not_large35 _ _ _).mpr hl
      have h2 : L.pieceEccMax ctx.graph (L.pieceOf v) ≤ smallEccMax35 L ctx.graph ctx.Δ := by
        unfold smallEccMax35
        exact Finset.le_sup (f := L.pieceEccMax ctx.graph)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      omega
  · refine max_le ?_ (max_le ?_ ?_)
    · exact Finset.sup_mono (Finset.subset_univ _)
    · unfold smallEccMax35
      exact Finset.sup_le fun p _ ↦ Finset.sup_mono (Finset.subset_univ _)
    · exact Finset.sup_le fun p _ ↦ Finset.sup_mono (Finset.subset_univ _)

public theorem ediam_eq35 (ctx : Section74Context n) (L : StaticData74 n)
    (hc : ctx.graph.Connected)
    (hclose : ∀ s, ctx.graph.dist (L.rep (L.pieceOf s)) s ≤ ctx.Δ) :
    ctx.graph.ediam =
      ((max (L.E ctx.graph) (max (smallEccMax35 L ctx.graph ctx.Δ) (largeEccMax35 ctx L)) : ℕ) :
        ℕ∞) := by
  rw [StaticData74.ediam_eq_sup_ecc hc, sup_ecc_eq35 ctx L hc hclose]

end BeyondImp035Partition

#print axioms BeyondImp035Partition.small35_iff_not_large35
#print axioms BeyondImp035Partition.mem_selected35_iff
#print axioms BeyondImp035Partition.largePieces74_subset_selected35
#print axioms BeyondImp035Partition.large35_sq_le
#print axioms BeyondImp035Partition.large35_delta_le_card
#print axioms BeyondImp035Partition.large35_delta_le_n
#print axioms BeyondImp035Partition.selected35_delta_le_n
#print axioms BeyondImp035Partition.large35_card_mul_sq_le
#print axioms BeyondImp035Partition.selected35_card_mul_sq_le
#print axioms BeyondImp035Partition.selected35_ground_sum_mul_sq_le
#print axioms BeyondImp035Partition.pieceFlags_le_three
#print axioms BeyondImp035Partition.small35_iff_flag
#print axioms BeyondImp035Partition.mem_selected35_iff_flag
#print axioms BeyondImp035Partition.sup_ecc_eq35
#print axioms BeyondImp035Partition.ediam_eq35
