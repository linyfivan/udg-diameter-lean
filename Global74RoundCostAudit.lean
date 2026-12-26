module

public import Leg74GlueAudit
public import Grow74QueryPieceAudit
public import Boundary74LogicAudit
public import View74SigBridgeAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

public theorem rc74_separated {row : List (ℕ × ℕ)} (h : row.Pairwise (fun a b ↦ a.2 < b.1)) :
    ∀ a ∈ row, ∀ b ∈ row, a ≠ b → a.2 < b.1 ∨ b.2 < a.1 := by
  induction h with
  | nil => intro a ha; simp at ha
  | @cons x l hx _ ih =>
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with ea | ha'
    · rcases List.mem_cons.mp hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hab
      · rw [ea]; exact Or.inl (hx b hb')
    · rcases List.mem_cons.mp hb with eb | hb'
      · rw [eb]; exact Or.inr (hx a ha')
      · exact ih a ha' b hb' hab

public theorem rc74_run_start {K : ℕ} {row : List (ℕ × ℕ)} (canon : CanonicalRuns row)
    (stops : ∀ r ∈ row, r.2 ≤ K) {r : ℕ × ℕ} (hr : r ∈ row) :
    ∃ h : r.1 < K, rowBits74 K row ⟨r.1, h⟩ = true ∧
      ∀ z : Fin K, z.val + 1 = r.1 → rowBits74 K row z = false := by
  obtain ⟨posAll, sepAll⟩ := canon
  have pos : r.1 < r.2 := posAll r hr
  have hK := stops r hr
  refine ⟨by omega, ?_, ?_⟩
  · simp only [rowBits74, decide_eq_true_eq]
    exact ⟨r, hr, le_rfl, pos⟩
  · intro z hz
    simp only [rowBits74, decide_eq_false_iff_not, not_exists, not_and]
    intro r' hr' lo hi
    by_cases e : r' = r
    · rw [e] at lo; omega
    · rcases rc74_separated sepAll r' hr' r hr e with h | h
      · omega
      · have := posAll r' hr'; omega

public theorem rc74_card_le_sum_filter {X : Type*} [DecidableEq X] (mem : RowBlock → Finset X) :
    ∀ (l : List RowBlock) (s : Finset X), (∀ x ∈ s, ∃ b ∈ l, x ∈ mem b) →
      s.card ≤ (l.map fun b ↦ (s.filter (· ∈ mem b)).card).sum
  | [], s, h => by
    have sub : s ⊆ ∅ := fun x hx ↦ by obtain ⟨b, hb, -⟩ := h x hx; simp at hb
    simpa using Finset.card_le_card sub
  | b :: l, s, h => by
    have split := Finset.card_filter_add_card_filter_not (s := s) (fun x ↦ x ∈ mem b)
    have rest := rc74_card_le_sum_filter mem l (s.filter (fun x ↦ ¬ x ∈ mem b)) (by
      intro x hx
      obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨b', hb', hx'⟩ := h x hxs
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact absurd hx' hxb
      · exact ⟨b', hb', hx'⟩)
    have mono : (l.map fun b' ↦ ((s.filter (fun x ↦ ¬ x ∈ mem b)).filter (· ∈ mem b')).card).sum ≤
        (l.map fun b' ↦ (s.filter (· ∈ mem b')).card).sum :=
      List.sum_le_sum fun b' _ ↦ Finset.card_le_card (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem rc74_sum_map_one_add {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun a ↦ 1 + f a).sum = l.length + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

public theorem rc74_length_le {K : ℕ} (e : Fin K ≃ Fin K) (lo hi : RowBlock → ℕ)
    {blocks : List RowBlock} {members : RowBlock → Finset (Fin K)}
    (interval : ∀ b ∈ blocks, ∀ x, x ∈ members b ↔ lo b ≤ (e x).val ∧ (e x).val < hi b)
    (covers : ∀ x, ∃ b ∈ blocks, x ∈ members b)
    {row : List (ℕ × ℕ)} (canon : CanonicalRuns row) (stops : ∀ r ∈ row, r.2 ≤ K)
    (g : Fin K → Bool) (hg : ∀ x, rowBits74 K row (e x) = g x) :
    row.length ≤ blocks.length + (blocks.map fun b ↦ (blockExceptions (members b) g
      (blockMajority (members b) g)).card).sum := by
  classical
  set bits := rowBits74 K row with hbits
  set X : Finset (Fin K) := Finset.univ.filter (fun x ↦ bits (e x) = true ∧
    ∀ z : Fin K, z.val + 1 = (e x).val → bits z = false) with hX
  have canon' := canon
  obtain ⟨posAll, sepAll⟩ := canon'
  have nd : (row.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine sepAll.imp_of_mem ?_
    intro a b ha _ hab
    have := posAll a ha
    omega
  have step1 : row.length ≤ X.card := by
    have sub : (row.map Prod.fst).toFinset ⊆ X.image (fun x ↦ (e x).val) := by
      intro a ha
      rw [List.mem_toFinset, List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      obtain ⟨h, one, zero⟩ := rc74_run_start canon stops hr
      refine Finset.mem_image.mpr ⟨e.symm ⟨r.1, h⟩, ?_, by simp⟩
      simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨one, zero⟩
    have := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd, List.length_map] at this
    exact this.trans Finset.card_image_le
  have step2 := rc74_card_le_sum_filter members blocks X (fun x _ ↦ covers x)
  have step3 : ∀ b ∈ blocks, (X.filter (· ∈ members b)).card ≤
      1 + (blockExceptions (members b) g (blockMajority (members b) g)).card := by
    intro b hb
    have memA : ∀ x, x ∈ X.filter (· ∈ members b) ↔
        (bits (e x) = true ∧ ∀ z : Fin K, z.val + 1 = (e x).val → bits z = false) ∧
          lo b ≤ (e x).val ∧ (e x).val < hi b := by
      intro x
      simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, interval b hb x]
    have memE : ∀ x c, x ∈ blockExceptions (members b) g c ↔
        (lo b ≤ (e x).val ∧ (e x).val < hi b) ∧ g x ≠ c := by
      intro x c
      simp only [blockExceptions, Finset.mem_filter, interval b hb x]
    cases hm : blockMajority (members b) g with
    | false =>
      have sub : X.filter (· ∈ members b) ⊆ blockExceptions (members b) g false := by
        intro x hx
        obtain ⟨⟨one, -⟩, range⟩ := (memA x).mp hx
        refine (memE x false).mpr ⟨range, ?_⟩
        rw [← hg x, one]
        decide
      have := Finset.card_le_card sub
      omega
    | true =>
      have split := Finset.card_filter_add_card_filter_not (s := X.filter (· ∈ members b))
        (fun x ↦ (e x).val = lo b)
      have first : ((X.filter (· ∈ members b)).filter (fun x ↦ (e x).val = lo b)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        exact e.injective (Fin.ext (hx'.trans hy'.symm))
      have second : ((X.filter (· ∈ members b)).filter (fun x ↦ ¬ (e x).val = lo b)).card ≤
          (blockExceptions (members b) g true).card := by
        refine Finset.card_le_card_of_injOn
          (fun x ↦ e.symm ⟨(e x).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (e x).isLt⟩) ?_ ?_
        · intro x hx
          have hx : x ∈ (X.filter (· ∈ members b)).filter (fun x ↦ ¬ (e x).val = lo b) := hx
          obtain ⟨hxA, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨⟨one, zero⟩, l1, h1⟩ := (memA x).mp hxA
          have zf := zero ⟨(e x).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (e x).isLt⟩
            (by simp only; omega)
          show _ ∈ blockExceptions (members b) g true
          refine (memE _ true).mpr ⟨?_, ?_⟩
          · simp only [Equiv.apply_symm_apply]; omega
          · rw [← hg]
            simp only [Equiv.apply_symm_apply]
            rw [zf]
            decide
        · intro x hx y hy hxy
          have hx : x ∈ (X.filter (· ∈ members b)).filter (fun x ↦ ¬ (e x).val = lo b) := hx
          have hy : y ∈ (X.filter (· ∈ members b)).filter (fun x ↦ ¬ (e x).val = lo b) := hy
          obtain ⟨hxA, hxne⟩ := Finset.mem_filter.mp hx
          obtain ⟨hyA, hyne⟩ := Finset.mem_filter.mp hy
          obtain ⟨-, lx, -⟩ := (memA x).mp hxA
          obtain ⟨-, ly, -⟩ := (memA y).mp hyA
          have h2 := congrArg (fun t ↦ (e t).val) hxy
          simp only [Equiv.apply_symm_apply] at h2
          exact e.injective (Fin.ext (by omega))
      omega
  have step4 : (blocks.map fun b ↦ (X.filter (· ∈ members b)).card).sum ≤
      (blocks.map fun b ↦ 1 + (blockExceptions (members b) g
        (blockMajority (members b) g)).card).sum :=
    List.sum_le_sum step3
  rw [rc74_sum_map_one_add] at step4
  omega

public theorem rc74_length_le_localRowCost {K : ℕ} (w : ℕ) (e : Fin K ≃ Fin K)
    (lo hi : RowBlock → ℕ) {blocks : List RowBlock} {members : RowBlock → Finset (Fin K)}
    (interval : ∀ b ∈ blocks, ∀ x, x ∈ members b ↔ lo b ≤ (e x).val ∧ (e x).val < hi b)
    (covers : ∀ x, ∃ b ∈ blocks, x ∈ members b)
    {row : List (ℕ × ℕ)} (canon : CanonicalRuns row) (stops : ∀ r ∈ row, r.2 ≤ K)
    (g : Fin K → Bool) (hg : ∀ x, rowBits74 K row (e x) = g x) :
    row.length ≤ localRowCost w blocks members g := by
  have h := rc74_length_le e lo hi interval covers canon stops g hg
  unfold localRowCost
  have hB := Nat.le_mul_of_pos_left blocks.length
    (show 0 < convBlockOverhead w by unfold convBlockOverhead; omega)
  have hM := Nat.le_mul_of_pos_left ((blocks.map fun b ↦ (blockExceptions (members b) g
      (blockMajority (members b) g)).card).sum)
    (show 0 < convMinorityCost w by unfold convMinorityCost; positivity)
  omega

public theorem RowBlockPartition.rc74_source_length_le {K w : ℕ} {T : Fin K ≃ Fin K}
    {blocks : List RowBlock} {members : RowBlock → Finset (Fin K)}
    (partition : RowBlockPartition (Equiv.refl (Fin K)) T blocks members)
    {row : List (ℕ × ℕ)} (canon : CanonicalRuns row) (stops : ∀ r ∈ row, r.2 ≤ K) :
    row.length ≤ localRowCost w blocks members (rowBits74 K row) :=
  rc74_length_le_localRowCost w (Equiv.refl _) (·.sourceLo) (·.sourceHi)
    (fun b hb x ↦ partition.sourceBlock b hb x) partition.covers canon stops _ (fun _ ↦ rfl)

public theorem RowBlockPartition.rc74_target_length_le {K w : ℕ} {S T : Fin K ≃ Fin K}
    {blocks : List RowBlock} {members : RowBlock → Finset (Fin K)}
    (partition : RowBlockPartition S T blocks members)
    {row : List (ℕ × ℕ)} (canon : CanonicalRuns row) (stops : ∀ r ∈ row, r.2 ≤ K)
    (g : Fin K → Bool) (hg : ∀ x, rowBits74 K row (T x) = g x) :
    row.length ≤ localRowCost w blocks members g :=
  rc74_length_le_localRowCost w T (·.destLo) (·.destHi)
    (fun b hb x ↦ partition.targetBlock b hb x) partition.covers canon stops g hg

#print axioms rc74_separated
#print axioms rc74_run_start
#print axioms rc74_card_le_sum_filter
#print axioms rc74_length_le
#print axioms rc74_length_le_localRowCost
#print axioms RowBlockPartition.rc74_source_length_le
#print axioms RowBlockPartition.rc74_target_length_le

section pieces
variable {n : ℕ}

@[expose] public noncomputable def largePieces74 (ctx : Section74Context n) (L : StaticData74 n) :
    Finset (Fin L.count) :=
  open Classical in
  Finset.univ.filter
    (fun p : Fin L.count ↦ L.Large (ctx.Δ ^ 2) p ∧ L.Retained ctx.graph ctx.Δ p)

@[expose] public noncomputable def pieceGround74 (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) : Finset (Fin n) :=
  relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ

@[expose] public noncomputable def layerCountUniv (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card

public theorem boundaryInsertions_card_le_univ (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (ground : Finset (Fin n)) :
    (boundaryInsertions G r s ground).card ≤ (boundaryInsertions G r s Finset.univ).card := by
  apply Finset.card_le_card
  intro x hx
  rw [mem_boundaryInsertions] at hx ⊢
  exact ⟨Finset.mem_univ _, hx.2⟩

public theorem layerCount_le_univ (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) :
    layerCount ctx L j ≤ layerCountUniv ctx L j := by
  unfold layerCount layerCountUniv largePieces74
  exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun s _ ↦
    boundaryInsertions_card_le_univ _ _ _ _

public theorem layerCountUniv_sum_le (ctx : Section74Context n) (L : StaticData74 n)
    (J : Finset ℕ) : ∑ j ∈ J, layerCountUniv ctx L j ≤ L.bd.card * n ∧
      ∑ j ∈ J, layerCountUniv ctx L j ≤ L.B * n := by
  classical
  set S := largePieces74 ctx L
  have unfoldJ : ∑ j ∈ J, layerCountUniv ctx L j =
      ∑ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd, ∑ j ∈ J,
        (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card := by
    unfold layerCountUniv
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  have perPiece : ∀ p, ∑ s ∈ L.piece p ∩ L.bd, ∑ j ∈ J,
      (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card ≤
        (L.piece p ∩ L.bd).card * n := by
    intro p
    have imageSum : ∀ s, ∑ j ∈ J,
        (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card =
        ∑ r ∈ J.image ctx.radius, (boundaryInsertions ctx.graph r s Finset.univ).card := fun s ↦
      (Finset.sum_image (f := fun r ↦ (boundaryInsertions ctx.graph r s Finset.univ).card)
        fun a _ b _ h ↦ ctx.radius_injective h).symm
    simp only [imageSum]
    refine (boundaryInsertionCount_all_le ctx.graph (L.piece p ∩ L.bd) Finset.univ
      (J.image ctx.radius)).trans ?_
    exact Nat.mul_le_mul_left _ (by simp)
  have first : ∑ j ∈ J, layerCountUniv ctx L j ≤ L.bd.card * n := by
    rw [unfoldJ]
    calc _ ≤ ∑ p ∈ S, (L.piece p ∩ L.bd).card * n := Finset.sum_le_sum fun p _ ↦ perPiece p
      _ ≤ ∑ p : Fin L.count, (L.piece p ∩ L.bd).card * n :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = L.bd.card * n := by rw [← Finset.sum_mul, L.sum_card_piece_inter_bd]
  exact ⟨first, first.trans (Nat.mul_le_mul_right _ L.bd_card_le)⟩

public theorem rc74_pieces_disjoint (L : StaticData74 n) (S : Finset (Fin L.count)) :
    Set.PairwiseDisjoint (↑S : Set (Fin L.count)) L.piece := by
  intro p _ q _ hpq
  show Disjoint (L.piece p) (L.piece q)
  rw [Finset.disjoint_left]
  intro v hp hq
  exact hpq ((L.mem_piece.mp hp).symm.trans (L.mem_piece.mp hq))

public theorem rc74_sum_piece_le (L : StaticData74 n) (S : Finset (Fin L.count)) :
    ∑ p ∈ S, (L.piece p).card ≤ n := by
  classical
  have h : ∑ p : Fin L.count, (L.piece p).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := L.pieceOf)
      (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card ?_) this.symm
    ext v
    simp [StaticData74.mem_piece]
  calc _ ≤ ∑ p : Fin L.count, (L.piece p).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = n := h

public theorem rc74_sum_piece_bd_le (L : StaticData74 n) (S : Finset (Fin L.count)) :
    ∑ p ∈ S, (L.piece p ∩ L.bd).card ≤ n := by
  calc _ ≤ ∑ p : Fin L.count, (L.piece p ∩ L.bd).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = L.bd.card := L.sum_card_piece_inter_bd
    _ ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

public theorem rc74_pieceGrpCount_le (L : StaticData74 n) (p : Fin L.count) :
    L.pieceGrpCount p ≤ (L.piece p).card := by
  classical
  unfold StaticData74.pieceGrpCount
  have sub : (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p) ⊆
      (L.piece p).image L.grpOf := by
    intro g hg
    obtain ⟨v, hv, hp⟩ := (Finset.mem_filter.mp hg).2
    exact Finset.mem_image.mpr ⟨v, L.mem_piece.mpr hp, hv⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end pieces

public theorem rc74_roundViewList_length_le (last : ℕ) :
    (roundViewList last).length ≤ 4 * last + 3 := by
  simp [roundViewList, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.add_comm]
  omega

public theorem rc74_view_slots_le {σ : ℕ} (view : RoundPathView) {slots : List (Fin (2 * σ + 1))}
    (nodup : slots.Nodup) (cover : ∀ s, s ∈ slots ↔ slotFamily σ s ∈ view.families) :
    slots.length ≤ 3 := by
  classical
  have fam : view.families.card ≤ 3 := by
    cases view <;> simp only [RoundPathView.families] <;>
      first | exact Finset.card_le_three | exact Finset.card_le_two.trans (by norm_num) |
        exact (Finset.card_singleton _).le.trans (by norm_num)
  rw [← List.toFinset_card_of_nodup nodup]
  refine le_trans ?_ fam
  rw [← Finset.card_image_of_injective _ (slotFamily_injective σ)]
  exact Finset.card_le_card fun f hf ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hf
    exact (cover s).mp (List.mem_toFinset.mp hs)

private theorem rc74_list_bound {α : Type*} (l : List α) (F f₁ f₂ f₃ f₄ : α → ℕ)
    (a₁ a₂ a₃ a₄ d : ℕ)
    (hF : ∀ x ∈ l, F x ≤ a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :
    (l.map F).sum ≤ a₁ * (l.map f₁).sum + a₂ * (l.map f₂).sum + a₃ * (l.map f₃).sum +
      a₄ * (l.map f₄).sum + l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hF x (by simp)
    have h2 := ih (fun y hy ↦ hF y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith [h1, h2]

private theorem rc74_finset_bound {α : Type*} (s : Finset α) (F f₁ f₂ f₃ f₄ : α → ℕ)
    (a₁ a₂ a₃ a₄ d : ℕ)
    (hF : ∀ x ∈ s, F x ≤ a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :
    ∑ x ∈ s, F x ≤ a₁ * ∑ x ∈ s, f₁ x + a₂ * ∑ x ∈ s, f₂ x + a₃ * ∑ x ∈ s, f₃ x +
      a₄ * ∑ x ∈ s, f₄ x + s.card * d := by
  calc ∑ x ∈ s, F x ≤ ∑ x ∈ s, (a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :=
        Finset.sum_le_sum hF
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]

private theorem rc74_flatMap_sum_ge {α β : Type*} (l : List α) (G : α → List β) (h : β → ℕ)
    (F : α → ℕ) (hF : ∀ a ∈ l, F a ≤ ((G a).map h).sum) :
    (l.map F).sum ≤ ((l.flatMap G).map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hF a (by simp)) (ih fun b hb ↦ hF b (by simp [hb]))

public theorem rc74_production_legs_le (last : ℕ) (f : RoundConversion → Bool → ℕ) :
    ((List.range last).map fun i ↦ f (.oldToSearch (i + 1)) true +
        (f (.previousToAuxiliary (i + 1)) true + f (.typedToAuxiliary (i + 1)) true)).sum +
      f (.oldToBoundary last) true ≤
    ((roundConversionList last).map fun step ↦ f step false + f step true).sum := by
  unfold roundConversionList
  rw [List.map_append, List.sum_append]
  refine le_trans (Nat.add_comm _ _).le (Nat.add_le_add ?_ (rc74_flatMap_sum_ge _ _ _ _ ?_))
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · intro i _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem rc74_mem_list {last i : ℕ} (hi : i ∈ List.range last) :
    RoundConversion.oldToSearch (i + 1) ∈ roundConversionList last ∧
    RoundConversion.previousToAuxiliary (i + 1) ∈ roundConversionList last ∧
    RoundConversion.typedToAuxiliary (i + 1) ∈ roundConversionList last := by
  unfold roundConversionList
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, hi, by simp⟩))

private theorem rc74_mem_boundary (last : ℕ) :
    RoundConversion.oldToBoundary last ∈ roundConversionList last := by
  unfold roundConversionList
  simp

#print axioms boundaryInsertions_card_le_univ
#print axioms layerCount_le_univ
#print axioms layerCountUniv_sum_le
#print axioms rc74_pieces_disjoint
#print axioms rc74_sum_piece_le
#print axioms rc74_sum_piece_bd_le
#print axioms rc74_pieceGrpCount_le
#print axioms rc74_roundViewList_length_le
#print axioms rc74_view_slots_le
#print axioms rc74_production_legs_le

public structure RoundConsts74 where
  T : ℕ → ℕ
  Qg : ℕ
  Ag : ℕ
  Kg : ℕ
  c5 : ℕ
  cU : ℕ

section schedule
variable {n : ℕ}

public structure RoundRun74 (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) where
  viewCost : RoundPathView → ℕ
  viewSlots : RoundPathView → ℕ
  orderCost : RoundConversion → ℕ
  restrictCost : RoundConversion → Bool → Fin L.count → ℕ
  legCost : RoundConversion → Bool → Fin L.count → ℕ
  q5Cost : ℕ → Fin L.count → ℕ
  q5MergeCost : ℕ → Fin L.count → ℕ
  q5OutRuns : ℕ → Fin L.count → ℕ
  q5Targets : ℕ → Fin L.count → ℕ
  unionCost : ℕ → Fin L.count → Fin n → ℕ
  boundaryCost : Fin L.count → Fin n → ℕ
  startCost : Fin L.count → ℕ

  data : RoundConversion → ConversionLegData n

  idx : RoundConversion → Bool → (p : Fin L.count) → Fin (pieceGround74 ctx L p).card → Fin n
  lblocks : RoundConversion → Bool → Fin L.count → List RowBlock
  lmembers : RoundConversion → Bool → (p : Fin L.count) → RowBlock →
    Finset (Fin (pieceGround74 ctx L p).card)
  transfer : RoundConversion → Bool → (p : Fin L.count) →
    Fin (pieceGround74 ctx L p).card ≃ Fin (pieceGround74 ctx L p).card

  rowIn : RoundConversion → Bool → Fin L.count → Fin n → List (ℕ × ℕ)

  rowOf : RoundConversion → Fin n → Fin ((2 * ctx.σ + 1) * n)

variable {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool}

public abbrev sel74 (L : StaticData74 n) (step : RoundConversion) (p : Fin L.count) :
    Finset (Fin n) :=
  step.centerClass.select (L.piece p) L.bd

@[expose] public noncomputable def lrc74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) (p : Fin L.count) (v : Fin n) : ℕ :=
  localRowCost (wordWidth 96 n) (r.lblocks step b p) (r.lmembers step b p)
    (rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v))

@[expose] public noncomputable def legLRC74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) (p : Fin L.count) : ℕ :=
  ∑ v ∈ sel74 L step p, lrc74 r step b p v

@[expose] public noncomputable def legTot74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) : ℕ :=
  ∑ p ∈ largePieces74 ctx L, legLRC74 r step b p

@[expose] public noncomputable def legWorkSum74 (r : RoundRun74 ctx L j draw) : ℕ :=
  ((roundConversionList ctx.σ).map fun step ↦ legTot74 r step false + legTot74 r step true).sum

@[expose] public noncomputable def legVertexCost74 (r : RoundRun74 ctx L j draw)
    (step : RoundConversion) (b : Bool) (p : Fin L.count) (v : Fin n) : ℕ :=
  7 * lrc74 r step b p v + 170 * (r.rowIn step b p v).length

@[expose] public noncomputable def legLoopBound74 (r : RoundRun74 ctx L j draw)
    (step : RoundConversion) (b : Bool) (p : Fin L.count) : ℕ :=
  ∑ v ∈ sel74 L step p, legVertexCost74 r step b p v + 404 * (L.piece p).card +
    51 * (pieceGround74 ctx L p).card + 240

@[expose] public noncomputable def legOut74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) (p : Fin L.count) (v : Fin n) : List (ℕ × ℕ) :=
  leg74OutRow L p step.centerClass (wordWidth 96 n) (r.lblocks step b p)
    (translateRunPosition (Equiv.refl _) (r.transfer step b p)) (r.rowIn step b p) v

@[expose] public noncomputable def legOutSum74 (r : RoundRun74 ctx L j draw)
    (step : RoundConversion) (b : Bool) (p : Fin L.count) : ℕ :=
  ∑ v ∈ L.piece p, (legOut74 r step b p v).length

@[expose] public def sampledRows74 (ctx : Section74Context n)
    (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) (view : RoundPathView) : ℕ :=
  (Finset.univ.filter fun i ↦ viewSample ctx.tag draw view i = true).card

@[expose] public def viewBound74 (K : RoundConsts74) (n rows F : ℕ) : ℕ :=
  rows * rowSteps K.T 153 n + (35 * n + 50) * rows + 200 * (n + 1) * (F + 1) +
    229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1)

@[expose] public def orderBound74 (n : ℕ) : ℕ := 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 1)

@[expose] public noncomputable def q5Bound74 (K : RoundConsts74) (r : RoundRun74 ctx L j draw)
    (i : ℕ) (p : Fin L.count) : ℕ :=
  K.Qg * (r.q5OutRuns i p + r.q5Targets i p) +
    K.Ag * legOutSum74 r (.oldToSearch (i + 1)) true p + 7000 * (L.piece p).card +
    L.pieceGrpCount p * K.Kg + K.c5

@[expose] public noncomputable def unionBound74 (K : RoundConsts74) (r : RoundRun74 ctx L j draw)
    (i : ℕ) (p : Fin L.count) (v : Fin n) : ℕ :=
  K.cU * ((legOut74 r (.previousToAuxiliary (i + 1)) true p v).length +
    (legOut74 r (.typedToAuxiliary (i + 1)) true p v).length + 1)

@[expose] public noncomputable def boundaryBound74 (r : RoundRun74 ctx L j draw)
    (p : Fin L.count) (s : Fin n) : ℕ :=
  76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
    220 * (legOut74 r (.oldToBoundary ctx.σ) true p s).length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510

public structure RoundRun74.Valid (K : RoundConsts74) (r : RoundRun74 ctx L j draw) : Prop where
  viewSlots_le : ∀ v ∈ roundViewList ctx.σ, r.viewSlots v ≤ 3
  viewCost_le : ∀ v ∈ roundViewList ctx.σ,
    r.viewCost v ≤ viewBound74 K n (sampledRows74 ctx draw v) (r.viewSlots v)
  orderCost_le : ∀ step ∈ roundConversionList ctx.σ, r.orderCost step ≤ orderBound74 n
  restrictCost_le : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    r.restrictCost step b p ≤ 381 * n + 440
  legCost_le : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    r.legCost step b p ≤ legLoopBound74 r step b p
  valid : ∀ step ∈ roundConversionList ctx.σ,
    (r.data step).Valid ctx.tag draw (ctx.rowMatrix j) step
  partition : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    RowBlockPartition (Equiv.refl _) (r.transfer step b p) (r.lblocks step b p)
      (r.lmembers step b p)
  restricted : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    RestrictedDescriptors (viewSample ctx.tag draw (step.legView b)) (ctx.rowMatrix j)
      (pieceGround74 ctx L p) (r.idx step b p) (r.lblocks step b p) (r.lmembers step b p)
  canonIn : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    ∀ v ∈ sel74 L step p, CanonicalRuns (r.rowIn step b p v) ∧
      ∀ x ∈ r.rowIn step b p v, x.2 ≤ (pieceGround74 ctx L p).card
  bitsIn : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    ∀ v ∈ sel74 L step p, rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v) =
      fun y ↦ ctx.rowMatrix j (r.rowOf step v) (r.idx step b p y)
  outOk : ∀ step ∈ roundConversionList ctx.σ, ∀ b, ∀ p ∈ largePieces74 ctx L,
    ∀ v ∈ sel74 L step p,
      CanonicalRuns (leg74ConvRow (wordWidth 96 n) (r.lblocks step b p)
        (translateRunPosition (Equiv.refl _) (r.transfer step b p)) (r.rowIn step b p v)) ∧
      ∀ x, rowBits74 (pieceGround74 ctx L p).card (leg74ConvRow (wordWidth 96 n)
        (r.lblocks step b p) (translateRunPosition (Equiv.refl _) (r.transfer step b p))
        (r.rowIn step b p v)) (r.transfer step b p x) =
        rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v) x
  rowOf_mem : ∀ step ∈ roundConversionList ctx.σ, ∀ p ∈ largePieces74 ctx L,
    ∀ v ∈ sel74 L step p,
      r.rowOf step v ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd
  rowOf_inj : ∀ step ∈ roundConversionList ctx.σ, ∀ p ∈ largePieces74 ctx L,
    Set.InjOn (r.rowOf step) ↑(sel74 L step p)
  q5Cost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, r.q5Cost i p ≤ q5Bound74 K r i p
  q5Targets_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L,
    r.q5Targets i p ≤ 25 * (L.piece p).card
  q5MergeCost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L,
    r.q5MergeCost i p ≤ K.cU * (r.q5OutRuns i p + r.q5Targets i p + 1)
  q5OutRuns_le : ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, r.q5OutRuns i p).sum ≤
    roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ
  unionCost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p \ L.bd,
    r.unionCost i p v ≤ unionBound74 K r i p v
  boundaryCost_le : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
    r.boundaryCost p s ≤ boundaryBound74 r p s
  startCost_le : j = 0 → ∀ p ∈ largePieces74 ctx L, r.startCost p ≤ 185 * (L.piece p).card + 148

@[expose] public noncomputable def roundWork74 (r : RoundRun74 ctx L j draw) : ℕ :=
  ((roundViewList ctx.σ).map r.viewCost).sum +
  ((roundConversionList ctx.σ).map fun step ↦ r.orderCost step +
    ∑ p ∈ largePieces74 ctx L, (r.restrictCost step false p + r.legCost step false p +
      (r.restrictCost step true p + r.legCost step true p))).sum +
  ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L,
    (r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v)).sum +
  ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, r.boundaryCost p s +
  (if j = 0 then ∑ p ∈ largePieces74 ctx L, r.startCost p else 0)

end schedule

@[expose] public def fixedA74 (K : RoundConsts74) (σ n : ℕ) : ℕ :=
  (4 * σ + 3) * (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1)) +
  (5 * σ + 2) * (229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 1)) +
  (5 * σ + 2) * (808 * n) +
  σ * ((25 * K.Qg + 7000 + K.Kg + 26 * K.cU) * n) + 695 * n

@[expose] public def fixedB74 (K : RoundConsts74) (σ n large : ℕ) : ℕ :=
  (5 * σ + 2) * (large * (2 * (381 * n + 440) + 2 * (51 * n + 240))) +
  σ * (large * (K.c5 + K.cU)) + 148 * large

@[expose] public def roundCost74 (K : RoundConsts74) (σ n large X D Lay : ℕ) : ℕ :=
  ((397 + K.Ag + K.cU) * convLegFactor (wordWidth 96 n) + K.Qg + K.cU) * X +
  (4 * σ + 3) * (rowSteps K.T 153 n + 50 * (n + 1)) * D +
  (fixedA74 K σ n + fixedB74 K σ n large) +
  (76 + 570 * (Nat.clog 2 (n + 2) + 1)) * Lay

section proof
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} {K : RoundConsts74} {r : RoundRun74 ctx L j draw}

public theorem rc74_rowMatrix_eq (ctx : Section74Context n) (j : ℕ) :
    ctx.rowMatrix j = unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag ctx.center := rfl

public theorem rc74_rowIn_le (hr : r.Valid K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) {v : Fin n} (hv : v ∈ sel74 L step p) :
    (r.rowIn step b p v).length ≤ lrc74 r step b p v :=
  (hr.partition step listed b p hp).rc74_source_length_le
    (hr.canonIn step listed b p hp v hv).1 (hr.canonIn step listed b p hp v hv).2

public theorem rc74_legLoopBound_le (hr : r.Valid K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) :
    legLoopBound74 r step b p ≤
      177 * legLRC74 r step b p + 404 * (L.piece p).card + (51 * n + 240) := by
  unfold legLoopBound74 legLRC74
  rw [Finset.mul_sum]
  have hsum : ∑ v ∈ sel74 L step p, legVertexCost74 r step b p v ≤
      ∑ v ∈ sel74 L step p, 177 * lrc74 r step b p v := Finset.sum_le_sum fun v hv ↦ by
    have := rc74_rowIn_le hr listed b hp hv
    unfold legVertexCost74
    omega
  have hR : (pieceGround74 ctx L p).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

public theorem rc74_legOutSum_le (hr : r.Valid K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) :
    legOutSum74 r step b p ≤ legLRC74 r step b p := by
  classical
  unfold legOutSum74 legLRC74
  have pointwise : ∀ v ∈ L.piece p, (legOut74 r step b p v).length ≤
      if v ∈ sel74 L step p then lrc74 r step b p v else 0 := by
    intro v _
    by_cases hs : v ∈ sel74 L step p
    · rw [ite_eq_left hs]
      have hout : legOut74 r step b p v = leg74ConvRow (wordWidth 96 n) (r.lblocks step b p)
          (translateRunPosition (Equiv.refl _) (r.transfer step b p)) (r.rowIn step b p v) := by
        unfold legOut74 leg74OutRow
        exact ite_eq_left hs
      rw [hout]
      obtain ⟨canon, bitsEq⟩ := hr.outOk step listed b p hp v hs
      exact (hr.partition step listed b p hp).rc74_target_length_le canon
        (leg74ConvRow_stop_le (hr.partition step listed b p hp)
          (hr.canonIn step listed b p hp v hs).1) _ bitsEq
    · rw [ite_eq_right hs]
      have hout : legOut74 r step b p v = [] := by
        unfold legOut74 leg74OutRow
        exact ite_eq_right hs
      rw [hout]
      rfl
  calc ∑ v ∈ L.piece p, (legOut74 r step b p v).length
      ≤ ∑ v ∈ L.piece p, (if v ∈ sel74 L step p then lrc74 r step b p v else 0) :=
        Finset.sum_le_sum pointwise
    _ = ∑ v ∈ (L.piece p).filter (· ∈ sel74 L step p), lrc74 r step b p v :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ v ∈ sel74 L step p, lrc74 r step b p v :=
        Finset.sum_le_sum_of_subset fun v hv ↦ (Finset.mem_filter.mp hv).2

public theorem rc74_legLRC_le_legWork (hr : r.Valid K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) :
    legLRC74 r step b p ≤
      ∑ i ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd,
        localRowCost (wordWidth 96 n) (r.lblocks step b p) (r.lmembers step b p)
          (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag ctx.center i
            (r.idx step b p y)) := by
  classical
  unfold legLRC74
  calc ∑ v ∈ sel74 L step p, lrc74 r step b p v
      = ∑ v ∈ sel74 L step p, localRowCost (wordWidth 96 n) (r.lblocks step b p)
          (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag
            ctx.center (r.rowOf step v) (r.idx step b p y)) :=
        Finset.sum_congr rfl fun v hv ↦ by
          unfold lrc74
          rw [hr.bitsIn step listed b p hp v hv]
          rfl
    _ = ∑ i ∈ (sel74 L step p).image (r.rowOf step), localRowCost (wordWidth 96 n)
          (r.lblocks step b p) (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind
            (ctx.radius j) ctx.tag ctx.center i (r.idx step b p y)) :=
        (Finset.sum_image (f := fun i ↦ localRowCost (wordWidth 96 n) (r.lblocks step b p)
          (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag
            ctx.center i (r.idx step b p y))) (hr.rowOf_inj step listed p hp)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        exact hr.rowOf_mem step listed p hp v hv

public theorem rc74_legWorkSum_le (hr : r.Valid K) :
    legWorkSum74 r ≤ convLegFactor (wordWidth 96 n) *
      roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  have conv := roundConversionCost_le_roundLegBudgetSum_restricted ctx.point ctx.kind
    (ctx.radius j) ctx.tag ctx.center draw ctx.σ (wordWidth 96 n) r.data hr.valid
    (largePieces74 ctx L) L.piece (fun _ ↦ L.bd) (pieceGround74 ctx L)
    (rc74_pieces_disjoint L _) r.idx r.lblocks r.lmembers hr.restricted
  refine le_trans ?_ conv
  unfold legWorkSum74
  apply List.sum_le_sum
  intro step listed
  apply Nat.add_le_add
  · unfold legTot74 legWork
    exact Finset.sum_le_sum fun p hp ↦ rc74_legLRC_le_legWork hr listed false hp
  · unfold legTot74 legWork
    exact Finset.sum_le_sum fun p hp ↦ rc74_legLRC_le_legWork hr listed true hp

public theorem rc74_views_le (hr : r.Valid K) :
    ((roundViewList ctx.σ).map r.viewCost).sum ≤
      (4 * ctx.σ + 3) * ((rowSteps K.T 153 n + 50 * (n + 1)) *
          (Finset.univ.filter fun i ↦ draw i = true).card +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) := by
  set D := (Finset.univ.filter fun i ↦ draw i = true).card
  have per : ∀ v ∈ roundViewList ctx.σ, r.viewCost v ≤
      0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + ((rowSteps K.T 153 n + 50 * (n + 1)) * D +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) := by
    intro v hv
    have hc := hr.viewCost_le v hv
    have hs := hr.viewSlots_le v hv
    have hrows : sampledRows74 ctx draw v ≤ D := by
      unfold sampledRows74
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, viewSample, Bool.and_eq_true]
        at hi ⊢
      exact hi.2
    unfold viewBound74 at hc
    have h1 := Nat.mul_le_mul_right (rowSteps K.T 153 n) hrows
    have h2 := Nat.mul_le_mul (show 35 * n + 50 ≤ 50 * (n + 1) by omega) hrows
    have h3 := Nat.mul_le_mul_left (200 * (n + 1)) (show r.viewSlots v + 1 ≤ 4 by omega)
    linarith [h1, h2, h3, hc]
  have hl := rc74_list_bound (roundViewList ctx.σ) r.viewCost (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) 0 0 0 0 _ per
  have len := rc74_roundViewList_length_le ctx.σ
  have hm := Nat.mul_le_mul_right ((rowSteps K.T 153 n + 50 * (n + 1)) * D +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) len
  simp only [zero_mul, zero_add] at hl
  omega

public theorem rc74_conv_le (hr : r.Valid K) :
    ((roundConversionList ctx.σ).map fun step ↦ r.orderCost step +
      ∑ p ∈ largePieces74 ctx L, (r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p))).sum ≤
    177 * legWorkSum74 r + (5 * ctx.σ + 2) * (orderBound74 n + (808 * n +
      (largePieces74 ctx L).card * (2 * (381 * n + 440) + 2 * (51 * n + 240)))) := by
  set S := largePieces74 ctx L
  have per : ∀ step ∈ roundConversionList ctx.σ, r.orderCost step +
      ∑ p ∈ S, (r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p)) ≤
      177 * (legTot74 r step false + legTot74 r step true) + 0 * 0 + 0 * 0 + 0 * 0 +
        (orderBound74 n + (808 * n + S.card * (2 * (381 * n + 440) + 2 * (51 * n + 240)))) := by
    intro step listed
    have ho := hr.orderCost_le step listed
    have hp := rc74_finset_bound S
      (fun p ↦ r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p))
      (legLRC74 r step false) (legLRC74 r step true) (fun p ↦ (L.piece p).card) (fun _ ↦ 0)
      177 177 808 0 (2 * (381 * n + 440) + 2 * (51 * n + 240)) (fun p hp ↦ by
        have a1 := hr.restrictCost_le step listed false p hp
        have a2 := hr.restrictCost_le step listed true p hp
        have a3 := (hr.legCost_le step listed false p hp).trans
          (rc74_legLoopBound_le hr listed false hp)
        have a4 := (hr.legCost_le step listed true p hp).trans
          (rc74_legLoopBound_le hr listed true hp)
        omega)
    beta_reduce at hp
    have hP := rc74_sum_piece_le L S
    have e1 : ∑ p ∈ S, legLRC74 r step false p = legTot74 r step false := rfl
    have e2 : ∑ p ∈ S, legLRC74 r step true p = legTot74 r step true := rfl
    rw [e1, e2] at hp
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at hp
    linarith [hp, hP, ho]
  have hl := rc74_list_bound (roundConversionList ctx.σ) _ (fun step ↦ legTot74 r step false +
    legTot74 r step true) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 177 0 0 0 _ per
  rw [roundConversionList_length] at hl
  simp only [zero_mul, add_zero] at hl
  exact hl

private theorem rc74_sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

public theorem rc74_prod_le (hr : r.Valid K) :
    ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L,
      (r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v)).sum ≤
    (K.Qg + K.cU) * roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ +
      K.Ag * ((List.range ctx.σ).map fun i ↦ legTot74 r (.oldToSearch (i + 1)) true).sum +
      K.cU * ((List.range ctx.σ).map fun i ↦ legTot74 r (.previousToAuxiliary (i + 1)) true +
        legTot74 r (.typedToAuxiliary (i + 1)) true).sum +
      ctx.σ * ((25 * K.Qg + 7000 + K.Kg + 26 * K.cU) * n +
        (largePieces74 ctx L).card * (K.c5 + K.cU)) := by
  set S := largePieces74 ctx L
  have per : ∀ i ∈ List.range ctx.σ, ∑ p ∈ S,
      (r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v) ≤
      (K.Qg + K.cU) * (∑ p ∈ S, r.q5OutRuns i p) +
        K.Ag * legTot74 r (.oldToSearch (i + 1)) true +
        K.cU * (legTot74 r (.previousToAuxiliary (i + 1)) true +
          legTot74 r (.typedToAuxiliary (i + 1)) true) + 0 * 0 +
        ((25 * K.Qg + 7000 + K.Kg + 26 * K.cU) * n + S.card * (K.c5 + K.cU)) := by
    intro i hi
    obtain ⟨mS, mA, mT⟩ := rc74_mem_list hi
    have hp := rc74_finset_bound S
      (fun p ↦ r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v)
      (fun p ↦ r.q5OutRuns i p) (legLRC74 r (.oldToSearch (i + 1)) true)
      (fun p ↦ legLRC74 r (.previousToAuxiliary (i + 1)) true p +
        legLRC74 r (.typedToAuxiliary (i + 1)) true p) (fun p ↦ (L.piece p).card)
      (K.Qg + K.cU) K.Ag K.cU (25 * K.Qg + 7000 + K.Kg + 26 * K.cU) (K.c5 + K.cU)
      (fun p hp ↦ by
        have q := hr.q5Cost_le i hi p hp
        have tg := hr.q5Targets_le i hi p hp
        have mg := hr.q5MergeCost_le i hi p hp
        have hrec5 := rc74_legOutSum_le hr mS true hp
        have grp := rc74_pieceGrpCount_le L p
        have uA := rc74_legOutSum_le hr mA true hp
        have uT := rc74_legOutSum_le hr mT true hp
        have un : ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v ≤
            K.cU * (legOutSum74 r (.previousToAuxiliary (i + 1)) true p +
              legOutSum74 r (.typedToAuxiliary (i + 1)) true p + (L.piece p).card) := by
          calc ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v
              ≤ ∑ v ∈ L.piece p \ L.bd, unionBound74 K r i p v :=
                Finset.sum_le_sum fun v hv ↦ hr.unionCost_le i hi p hp v hv
            _ ≤ ∑ v ∈ L.piece p, unionBound74 K r i p v :=
                Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = _ := by
                unfold unionBound74 legOutSum74
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_const, smul_eq_mul, mul_one]
        unfold q5Bound74 at q
        have e1 := Nat.mul_le_mul_left K.Qg tg
        have e2 := Nat.mul_le_mul_left K.Ag hrec5
        have e3 := Nat.mul_le_mul_right K.Kg grp
        have e4 := Nat.mul_le_mul_left K.cU tg
        have e5 := Nat.mul_le_mul_left K.cU (Nat.add_le_add (Nat.add_le_add uA uT) (le_refl
          (L.piece p).card))
        linarith [q, mg, un, e1, e2, e3, e4, e5])
    beta_reduce at hp
    have hP := rc74_sum_piece_le L S
    have e6 := Nat.mul_le_mul_left (25 * K.Qg + 7000 + K.Kg + 26 * K.cU) hP
    have eq : ∑ p ∈ S, (legLRC74 r (.previousToAuxiliary (i + 1)) true p +
        legLRC74 r (.typedToAuxiliary (i + 1)) true p) =
        legTot74 r (.previousToAuxiliary (i + 1)) true +
          legTot74 r (.typedToAuxiliary (i + 1)) true := by
      unfold legTot74
      exact Finset.sum_add_distrib
    have eqS : ∑ p ∈ S, legLRC74 r (.oldToSearch (i + 1)) true p =
        legTot74 r (.oldToSearch (i + 1)) true := rfl
    rw [eq, eqS] at hp
    linarith [hp, e6]
  have hsum := rc74_list_bound (List.range ctx.σ) _ (fun i ↦ ∑ p ∈ S, r.q5OutRuns i p)
    (fun i ↦ legTot74 r (.oldToSearch (i + 1)) true)
    (fun i ↦ legTot74 r (.previousToAuxiliary (i + 1)) true +
      legTot74 r (.typedToAuxiliary (i + 1)) true) (fun _ ↦ 0)
    (K.Qg + K.cU) K.Ag K.cU 0 _ per
  have out := Nat.mul_le_mul_left (K.Qg + K.cU) hr.q5OutRuns_le
  rw [List.length_range] at hsum
  simp only [zero_mul, add_zero] at hsum
  linarith [hsum, out]

public theorem rc74_boundary_le (hr : r.Valid K) :
    ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, r.boundaryCost p s ≤
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) * layerCountUniv ctx L j +
        220 * legTot74 r (.oldToBoundary ctx.σ) true + 510 * n := by
  set S := largePieces74 ctx L
  have mB := rc74_mem_boundary ctx.σ
  have per : ∀ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd, r.boundaryCost p s ≤
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) *
          (∑ s ∈ L.piece p ∩ L.bd,
            (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card) +
        220 * legLRC74 r (.oldToBoundary ctx.σ) true p + 510 * (L.piece p ∩ L.bd).card +
        0 * 0 + 0 := by
    intro p hp
    have hs := rc74_finset_bound (L.piece p ∩ L.bd) (r.boundaryCost p)
      (fun s ↦ (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card)
      (fun s ↦ (legOut74 r (.oldToBoundary ctx.σ) true p s).length) (fun _ ↦ 0) (fun _ ↦ 0)
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) 220 0 0 510 (fun s hs ↦ by
        have c := hr.boundaryCost_le p hp s hs
        unfold boundaryBound74 at c
        have k := boundaryInsertions_card_le_univ ctx.graph (ctx.radius j) s
          (pieceGround74 ctx L p)
        have k' := Nat.mul_le_mul_left 570
          (Nat.mul_le_mul_right (Nat.clog 2 (n + 2) + 1) k)
        linarith [c, k'])
    beta_reduce at hs
    have sub : ∑ s ∈ L.piece p ∩ L.bd, (legOut74 r (.oldToBoundary ctx.σ) true p s).length ≤
        legLRC74 r (.oldToBoundary ctx.σ) true p :=
      (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans
        (rc74_legOutSum_le hr mB true hp)
    have e := Nat.mul_le_mul_left 220 sub
    simp only [zero_mul, add_zero] at hs
    linarith [hs, e]
  have h := rc74_finset_bound S _ (fun p ↦ ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card)
    (legLRC74 r (.oldToBoundary ctx.σ) true) (fun p ↦ (L.piece p ∩ L.bd).card) (fun _ ↦ 0)
    (76 + 570 * (Nat.clog 2 (n + 2) + 1)) 220 510 0 0 per
  beta_reduce at h
  have hb := rc74_sum_piece_bd_le L S
  have eqT : ∑ p ∈ S, legLRC74 r (.oldToBoundary ctx.σ) true p =
      legTot74 r (.oldToBoundary ctx.σ) true := rfl
  have eqL : ∑ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card =
      layerCountUniv ctx L j := rfl
  rw [eqT, eqL] at h
  simp only [zero_mul, add_zero, mul_zero] at h
  linarith [h, hb]

public theorem roundWork74_le_roundCost74 (hr : r.Valid K) :
    roundWork74 r ≤ roundCost74 K ctx.σ n (largePieces74 ctx L).card
      (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ)
      (Finset.univ.filter fun i ↦ draw i = true).card (layerCountUniv ctx L j) := by
  have hV := rc74_views_le hr
  have hC := rc74_conv_le hr
  have hP := rc74_prod_le hr
  have hB := rc74_boundary_le hr
  have hW := rc74_legWorkSum_le hr
  have hrec := rc74_production_legs_le ctx.σ (legTot74 r)
  have hsplit := rc74_sum_map_add (List.range ctx.σ)
    (fun i ↦ legTot74 r (.oldToSearch (i + 1)) true)
    (fun i ↦ legTot74 r (.previousToAuxiliary (i + 1)) true +
      legTot74 r (.typedToAuxiliary (i + 1)) true)
  have hrecW : ((List.range ctx.σ).map fun i ↦ legTot74 r (.oldToSearch (i + 1)) true +
      (legTot74 r (.previousToAuxiliary (i + 1)) true +
        legTot74 r (.typedToAuxiliary (i + 1)) true)).sum +
      legTot74 r (.oldToBoundary ctx.σ) true ≤ legWorkSum74 r := hrec
  have hstart : (if j = 0 then ∑ p ∈ largePieces74 ctx L, r.startCost p else 0) ≤
      185 * n + 148 * (largePieces74 ctx L).card := by
    split_ifs with h0
    · have h := rc74_finset_bound (largePieces74 ctx L) r.startCost (fun p ↦ (L.piece p).card)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 185 0 0 0 148 (fun p hp ↦ by
          have := hr.startCost_le h0 p hp
          omega)
      have hp := rc74_sum_piece_le L (largePieces74 ctx L)
      beta_reduce at h
      simp only [zero_mul, add_zero] at h
      omega
    · omega
  set A5 := ((List.range ctx.σ).map fun i ↦ legTot74 r (.oldToSearch (i + 1)) true).sum
  set A11 := ((List.range ctx.σ).map fun i ↦ legTot74 r (.previousToAuxiliary (i + 1)) true +
      legTot74 r (.typedToAuxiliary (i + 1)) true).sum
  set A13 := legTot74 r (.oldToBoundary ctx.σ) true
  set W := legWorkSum74 r
  set X := roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ
  have m1 : K.Ag * A5 ≤ K.Ag * W := Nat.mul_le_mul_left _ (by omega)
  have m2 : K.cU * A11 ≤ K.cU * W := Nat.mul_le_mul_left _ (by omega)
  have m4 : (397 + K.Ag + K.cU) * W ≤
      (397 + K.Ag + K.cU) * (convLegFactor (wordWidth 96 n) * X) := Nat.mul_le_mul_left _ hW
  unfold orderBound74 at hC
  unfold roundWork74 roundCost74 fixedA74 fixedB74
  linarith [hV, hC, hP, hB, hstart, m1, m2, m4, hrecW, hsplit]

end proof

public structure Factors74 where
  conv : ℕ
  geom : ℕ
  row : ℕ

@[expose] public def convConst74 (K : RoundConsts74) (σ n : ℕ) : ℕ :=
  (4 * (800 + 229 * (2 * Nat.clog 2 (n + 2) + 1)) + 5 * (229 * (3 * Nat.clog 2 (n + 2) + 1)) +
    (4040 + 7000 + 26 * K.cU + 695)) +
  (680 * (5 * σ + 2) * 2 + σ * (K.c5 + K.cU) + 148) +
  50 * (4 * σ + 3) + (76 + 570 * (Nat.clog 2 (n + 2) + 1))

@[expose] public def roundFactors74 (K : RoundConsts74) (σ n : ℕ) : Factors74 where
  conv := (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K σ n
  geom := K.Ag * convLegFactor (wordWidth 96 n) + K.Qg + (25 * K.Qg + K.Kg)
  row := (4 * σ + 3) * rowSteps K.T 153 n

private theorem rc74_affine_core (σ n large X D Lay rs C G aX cA cB aL FA FB : ℕ)
    (hX : aX ≤ C + G) (hA : FA ≤ (σ + 1) * (n + 1) * cA) (hcA : cA ≤ C + G)
    (hB : FB ≤ cB * ((n + 1) * large)) (hcB : cB ≤ C)
    (hD : 50 * (4 * σ + 3) ≤ C) (hL : aL ≤ C) :
    aX * X + (4 * σ + 3) * (rs + 50 * (n + 1)) * D + (FA + FB) + aL * Lay ≤
      (C + G) * (X + (σ + 1) * (n + 1)) + ((4 * σ + 3) * rs + C * (n + 1)) * D +
        C * (n + 1) * (large + 1) + C * Lay := by
  have h1 := Nat.mul_le_mul_right X hX
  have h2 := Nat.mul_le_mul_left ((σ + 1) * (n + 1)) hcA
  have h3 := Nat.mul_le_mul_right ((n + 1) * large) hcB
  have h4 := Nat.mul_le_mul_right ((n + 1) * D) hD
  have h5 := Nat.mul_le_mul_right Lay hL
  have h6 : C * (n + 1) * large ≤ C * (n + 1) * (large + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  linarith [h1, h2, h3, h4, h5, h6, hA, hB]

private theorem rc74_fixedA_le (K : RoundConsts74) (σ n : ℕ) :
    fixedA74 K σ n ≤ (σ + 1) * (n + 1) *
      (4 * (800 + 229 * (2 * Nat.clog 2 (n + 2) + 1)) +
        5 * (229 * (3 * Nat.clog 2 (n + 2) + 1)) + (4040 + 7000 + 26 * K.cU + 695) +
        (25 * K.Qg + K.Kg)) := by
  unfold fixedA74
  have t1 := Nat.mul_le_mul_right ((n + 1) * (800 + 229 * (2 * Nat.clog 2 (n + 2) + 1)))
    (show 4 * σ + 3 ≤ 4 * (σ + 1) by omega)
  have t2 := Nat.mul_le_mul_right ((n + 1) * (229 * (3 * Nat.clog 2 (n + 2) + 1)))
    (show 5 * σ + 2 ≤ 5 * (σ + 1) by omega)
  have t3 := Nat.mul_le_mul (show 5 * σ + 2 ≤ 5 * (σ + 1) by omega)
    (show 808 * n ≤ 808 * (n + 1) by omega)
  have t4 := Nat.mul_le_mul (show σ ≤ σ + 1 by omega)
    (Nat.mul_le_mul_left (25 * K.Qg + 7000 + K.Kg + 26 * K.cU) (show n ≤ n + 1 by omega))
  have t5 : n ≤ (σ + 1) * (n + 1) := by nlinarith [Nat.zero_le (σ * n)]
  linarith [t1, t2, t3, t4, t5]

private theorem rc74_fixedB_le (K : RoundConsts74) (σ n large : ℕ) :
    fixedB74 K σ n large ≤ (680 * (5 * σ + 2) * 2 + σ * (K.c5 + K.cU) + 148) *
      ((n + 1) * large) := by
  unfold fixedB74
  have u0 : large ≤ (n + 1) * large := Nat.le_mul_of_pos_left _ (by omega)
  have u1 := Nat.mul_le_mul_left (5 * σ + 2)
    (Nat.mul_le_mul_left large (show 2 * (381 * n + 440) + 2 * (51 * n + 240) ≤
      1360 * (n + 1) by omega))
  have u2 := Nat.mul_le_mul_left (σ * (K.c5 + K.cU)) u0
  linarith [u0, u1, u2]

public theorem roundCost74_le_factors (K : RoundConsts74) (σ n large X D Lay : ℕ) :
    roundCost74 K σ n large X D Lay ≤
      ((roundFactors74 K σ n).conv + (roundFactors74 K σ n).geom) * (X + (σ + 1) * (n + 1)) +
      ((roundFactors74 K σ n).row + (roundFactors74 K σ n).conv * (n + 1)) * D +
      (roundFactors74 K σ n).conv * (n + 1) * (large + 1) +
      (roundFactors74 K σ n).conv * Lay := by
  have z1 := Nat.zero_le (σ * (K.c5 + K.cU))
  have z2 := Nat.zero_le σ
  have z3 := Nat.zero_le K.cU
  have z4 := Nat.zero_le (Nat.clog 2 (n + 2))
  have hcc1 : 4 * (800 + 229 * (2 * Nat.clog 2 (n + 2) + 1)) +
      5 * (229 * (3 * Nat.clog 2 (n + 2) + 1)) + (4040 + 7000 + 26 * K.cU + 695) ≤
      convConst74 K σ n := by unfold convConst74; linarith
  have hcc2 : 680 * (5 * σ + 2) * 2 + σ * (K.c5 + K.cU) + 148 ≤ convConst74 K σ n := by
    unfold convConst74; linarith
  have hcc3 : 50 * (4 * σ + 3) ≤ convConst74 K σ n := by unfold convConst74; linarith
  have hcc4 : 76 + 570 * (Nat.clog 2 (n + 2) + 1) ≤ convConst74 K σ n := by
    unfold convConst74; linarith
  have hC : (roundFactors74 K σ n).conv =
      (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K σ n := rfl
  have hG : (roundFactors74 K σ n).geom =
      K.Ag * convLegFactor (wordWidth 96 n) + K.Qg + (25 * K.Qg + K.Kg) := rfl
  have hR : (roundFactors74 K σ n).row = (4 * σ + 3) * rowSteps K.T 153 n := rfl
  have hcost : roundCost74 K σ n large X D Lay =
      ((397 + K.Ag + K.cU) * convLegFactor (wordWidth 96 n) + K.Qg + K.cU) * X +
      (4 * σ + 3) * (rowSteps K.T 153 n + 50 * (n + 1)) * D +
      (fixedA74 K σ n + fixedB74 K σ n large) +
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) * Lay := rfl
  rw [hC, hG, hR, hcost]
  have ccC : convConst74 K σ n ≤
      (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K σ n :=
    Nat.le_add_left _ _
  have hcA : 4 * (800 + 229 * (2 * Nat.clog 2 (n + 2) + 1)) +
        5 * (229 * (3 * Nat.clog 2 (n + 2) + 1)) + (4040 + 7000 + 26 * K.cU + 695) +
        (25 * K.Qg + K.Kg) ≤
      (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K σ n +
        (K.Ag * convLegFactor (wordWidth 96 n) + K.Qg + (25 * K.Qg + K.Kg)) := by
    linarith [hcc1, Nat.zero_le ((397 + K.cU) * convLegFactor (wordWidth 96 n)),
      Nat.zero_le (K.Ag * convLegFactor (wordWidth 96 n)), Nat.zero_le K.cU, Nat.zero_le K.Qg]
  have hX : (397 + K.Ag + K.cU) * convLegFactor (wordWidth 96 n) + K.Qg + K.cU ≤
      (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K σ n +
        (K.Ag * convLegFactor (wordWidth 96 n) + K.Qg + (25 * K.Qg + K.Kg)) := by
    linarith [Nat.zero_le (convConst74 K σ n), Nat.zero_le K.Qg, Nat.zero_le K.Kg]
  exact rc74_affine_core σ n large X D Lay (rowSteps K.T 153 n) _ _ _ _ _ _ _ _ hX
    (rc74_fixedA_le K σ n) hcA (rc74_fixedB_le K σ n large) (hcc2.trans ccC)
    (hcc3.trans ccC) (hcc4.trans ccC)

public theorem roundWork74_le_factors {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {j : ℕ} {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} {K : RoundConsts74}
    {r : RoundRun74 ctx L j draw} (hr : r.Valid K) :
    roundWork74 r ≤
      ((roundFactors74 K ctx.σ n).conv + (roundFactors74 K ctx.σ n).geom) *
          (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ + (ctx.σ + 1) * (n + 1)) +
        ((roundFactors74 K ctx.σ n).row + (roundFactors74 K ctx.σ n).conv * (n + 1)) *
          (Finset.univ.filter fun i ↦ draw i = true).card +
        (roundFactors74 K ctx.σ n).conv * (n + 1) * ((largePieces74 ctx L).card + 1) +
        (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j :=
  (roundWork74_le_roundCost74 hr).trans (roundCost74_le_factors K _ _ _ _ _ _)

public theorem rc74_view_rows {n : ℕ} (ctx : Section74Context n)
    (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) (view : RoundPathView)
    (row : Fin ((2 * ctx.σ + 1) * n) → Fin n → Bool) {blocks : List (List (Fin n → Bool))}
    {idx : List (Fin ((2 * ctx.σ + 1) * n))}
    (rowsOk : SampleRowList (viewSample ctx.tag draw view) row idx blocks.flatten) :
    blocks.flatten.length = sampledRows74 ctx draw view :=
  view74Rows_length_eq ctx.tag draw view row rowsOk

public theorem q5_cost_nat {k runs tg rec P grp c5 : ℕ} {a A K0 : ℝ}
    (h : (k : ℝ) ≤ a * ((runs : ℝ) + tg) + 25 * A * (rec : ℝ) + 7000 * (P : ℝ) +
      (grp : ℝ) * (25 * K0 + 2953) + (c5 : ℝ)) :
    k ≤ ⌈a⌉₊ * (runs + tg) + ⌈25 * A⌉₊ * rec + 7000 * P + grp * ⌈25 * K0 + 2953⌉₊ + c5 := by
  have h1 : a * ((runs : ℝ) + tg) ≤ (⌈a⌉₊ : ℝ) * ((runs : ℝ) + tg) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil a) (by positivity)
  have h2 : 25 * A * (rec : ℝ) ≤ (⌈25 * A⌉₊ : ℝ) * rec :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have h3 : (grp : ℝ) * (25 * K0 + 2953) ≤ (grp : ℝ) * (⌈25 * K0 + 2953⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have key : (k : ℝ) ≤ ((⌈a⌉₊ * (runs + tg) + ⌈25 * A⌉₊ * rec + 7000 * P +
      grp * ⌈25 * K0 + 2953⌉₊ + c5 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast key

@[expose] public noncomputable def queryConsts74 (T : ℕ → ℕ) (C C1 ε : ℝ) (n cU : ℕ) :
    RoundConsts74 where
  T := T
  Qg := ⌈C * (n : ℝ) ^ ε + 200⌉₊
  Ag := ⌈25 * q5RecSlope C1 ε n⌉₊
  Kg := ⌈25 * q5RecConst C1 ε n + 2953⌉₊
  c5 := 4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115
  cU := cU

#print axioms rc74_rowMatrix_eq
#print axioms rc74_rowIn_le
#print axioms rc74_legLoopBound_le
#print axioms rc74_legOutSum_le
#print axioms rc74_legLRC_le_legWork
#print axioms rc74_legWorkSum_le
#print axioms rc74_views_le
#print axioms rc74_conv_le
#print axioms rc74_prod_le
#print axioms rc74_boundary_le
#print axioms roundWork74_le_roundCost74
#print axioms roundCost74_le_factors
#print axioms roundWork74_le_factors
#print axioms rc74_view_rows
#print axioms q5_cost_nat

end BaselineAudit
