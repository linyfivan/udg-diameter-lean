module

public import Static74Audit
public import Runs74UnionAudit
public import Piece74RanksAudit

namespace BaselineAudit

open scoped BigOperators

section logic
variable {n : ℕ}

@[expose] public def LocalRuns (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (X : Set (Fin n)) (runs : List (ℕ × ℕ)) : Prop :=
  X = (ground : Set (Fin n)) ∩ localRank order ground ⁻¹' runSet runs

@[expose] public noncomputable def layerPositions (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) : Finset ℕ :=
  (boundaryInsertions G r s ground).image (localRank order ground)

public theorem localRank_injOn (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    Set.InjOn (localRank order ground) (ground : Set (Fin n)) := by
  intro x hx y hy h
  calc x = restrictAt order ground ⟨localRank order ground x,
          localRank_lt_card order ground (Finset.mem_coe.mp hx)⟩ :=
        (restrictAt_localRank order ground (Finset.mem_coe.mp hx)).symm
    _ = restrictAt order ground ⟨localRank order ground y,
          localRank_lt_card order ground (Finset.mem_coe.mp hy)⟩ :=
        congrArg (restrictAt order ground) (Fin.ext h)
    _ = y := restrictAt_localRank order ground (Finset.mem_coe.mp hy)

public theorem mem_boundaryInsertions {G : SimpleGraph (Fin n)} {r : ℤ} {s : Fin n}
    {ground : Finset (Fin n)} {x : Fin n} :
    x ∈ boundaryInsertions G r s ground ↔ x ∈ ground ∧ x ∈ signedDistanceLayer G r s := by
  classical
  unfold boundaryInsertions
  exact Finset.mem_filter

public theorem layer_eq_localRanks (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    signedDistanceLayer G r s ∩ (ground : Set (Fin n)) =
      (ground : Set (Fin n)) ∩
        localRank order ground ⁻¹' (layerPositions G r s order ground : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨hl, hg⟩
    refine ⟨hg, ?_⟩
    simp only [Set.mem_preimage, Finset.mem_coe, layerPositions]
    exact Finset.mem_image_of_mem _ (mem_boundaryInsertions.mpr ⟨hg, hl⟩)
  · rintro ⟨hg, hm⟩
    simp only [Set.mem_preimage, Finset.mem_coe, layerPositions] at hm
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hm
    obtain ⟨yg, yl⟩ := mem_boundaryInsertions.mp hy
    have : y = x := localRank_injOn order ground (Finset.mem_coe.mpr yg) hg e
    subst this
    exact ⟨yl, hg⟩

public theorem layerPositions_card (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (layerPositions G r s order ground).card = (boundaryInsertions G r s ground).card := by
  unfold layerPositions
  refine Finset.card_image_of_injOn fun x hx y hy h ↦ ?_
  exact localRank_injOn order ground
    (Finset.mem_coe.mpr (mem_boundaryInsertions.mp (Finset.mem_coe.mp hx)).1)
    (Finset.mem_coe.mpr (mem_boundaryInsertions.mp (Finset.mem_coe.mp hy)).1) h

public theorem layerPositions_lt (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {q : ℕ}
    (hq : q ∈ layerPositions G r s order ground) : q < ground.card := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
  exact localRank_lt_card order ground (mem_boundaryInsertions.mp hy).1

public theorem pieceBoundary_localRuns (G : SimpleGraph (Fin n)) (r : ℤ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (prev : Fin n → Set (Fin n)) (s : Fin n)
    {as bs : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (posB : ∀ x ∈ bs, x.1 < x.2) (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (old : LocalRuns order ground (prev s) as)
    (layer : runSet bs = (layerPositions G r s order ground : Set ℕ)) :
    LocalRuns order ground (pieceBoundary G r (ground : Set (Fin n)) prev s) (unionRuns as bs) ∧
      CanonicalRuns (unionRuns as bs) ∧ (unionRuns as bs).length ≤ as.length + bs.length := by
  obtain ⟨pos, strict, cover, len⟩ := unionRuns_correct posA posB sortA sortB
  refine ⟨?_, ⟨pos, strict⟩, len⟩
  unfold LocalRuns at old ⊢
  rw [pieceBoundary, cover, Set.preimage_union, Set.inter_union_distrib_left, ← old,
    layer_eq_localRanks G r s order, layer]

@[expose] public def unitRuns (ps : List ℕ) : List (ℕ × ℕ) := ps.map fun p ↦ (p, p + 1)

public theorem runSet_unitRuns (ps : List ℕ) : runSet (unitRuns ps) = {x | x ∈ ps} := by
  ext x
  simp only [runSet, unitRuns, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, lo, hi⟩
    have : p = x := by simp only at lo hi; omega
    exact this ▸ hp
  · intro hx
    exact ⟨(x, x + 1), ⟨x, hx, rfl⟩, le_rfl, Nat.lt_succ_self x⟩

public theorem unionRuns_nil_left (bs : List (ℕ × ℕ)) : unionRuns [] bs = sweepRuns none bs := by
  unfold unionRuns mergeRuns
  rw [List.nil_merge]

@[expose] public noncomputable def layerRuns (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) : List (ℕ × ℕ) :=
  unionRuns [] (unitRuns ((layerPositions G r s order ground).sort))

public theorem layerRuns_spec (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    CanonicalRuns (layerRuns G r s order ground) ∧
      runSet (layerRuns G r s order ground) = (layerPositions G r s order ground : Set ℕ) ∧
      (layerRuns G r s order ground).length ≤ (boundaryInsertions G r s ground).card := by
  set ps := (layerPositions G r s order ground).sort
  have posU : ∀ x ∈ unitRuns ps, x.1 < x.2 := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_self p
  have sortU : (unitRuns ps).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    unfold unitRuns
    rw [List.pairwise_map]
    exact Finset.pairwise_sort _ _
  obtain ⟨pos, strict, cover, len⟩ :=
    unionRuns_correct (as := []) (bs := unitRuns ps) (by simp) posU List.Pairwise.nil sortU
  refine ⟨⟨pos, strict⟩, ?_, ?_⟩
  · change runSet (unionRuns [] (unitRuns ps)) = _
    rw [cover, runSet_unitRuns]
    ext x
    simp [runSet, ps]
  · change (unionRuns [] (unitRuns ps)).length ≤ _
    refine len.trans ?_
    simp [unitRuns, ps, Finset.length_sort, layerPositions_card]

public theorem pieceBoundary_layerRuns (G : SimpleGraph (Fin n)) (r : ℤ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (prev : Fin n → Set (Fin n)) (s : Fin n)
    {as : List (ℕ × ℕ)} (ca : CanonicalRuns as) (old : LocalRuns order ground (prev s) as) :
    LocalRuns order ground (pieceBoundary G r (ground : Set (Fin n)) prev s)
        (unionRuns as (layerRuns G r s order ground)) ∧
      CanonicalRuns (unionRuns as (layerRuns G r s order ground)) ∧
      (unionRuns as (layerRuns G r s order ground)).length ≤
        as.length + (boundaryInsertions G r s ground).card := by
  obtain ⟨⟨posL, strictL⟩, coverL, lenL⟩ := layerRuns_spec G r s order ground
  have sortC {l : List (ℕ × ℕ)} (h : CanonicalRuns l) : l.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    h.2.imp_of_mem fun ha _ lt ↦ ((h.1 _ ha).trans lt).le
  obtain ⟨rep, can, len⟩ := pieceBoundary_localRuns G r order ground prev s ca.1 (sortC ca)
    posL (sortC ⟨posL, strictL⟩) old coverL
  exact ⟨rep, can, len.trans (by omega)⟩

end logic

section static
variable {n : ℕ}

public theorem pieceRows_boundary_localRuns (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (init : Fin n → Set (Fin n)) (j : ℕ) {s : Fin n} (hs : s ∈ L.bd)
    (order : Fin n ≃ Fin n) {as bs : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (posB : ∀ x ∈ bs, x.1 < x.2) (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (old : LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
      (pieceRows ctx.graph ctx.kind ctx.σ
        (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
        ctx.r0 init j s) as)
    (layer : runSet bs = (layerPositions ctx.graph (ctx.radius j) s order
      (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) : Set ℕ)) :
    LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
        (pieceRows ctx.graph ctx.kind ctx.σ
          (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
          ctx.r0 init (j + 1) s) (unionRuns as bs) ∧
      CanonicalRuns (unionRuns as bs) ∧ (unionRuns as bs).length ≤ as.length + bs.length := by
  have region := relevantFinset_coe ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ
  have step : pieceRows ctx.graph ctx.kind ctx.σ
      (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
      ctx.r0 init (j + 1) s =
      pieceBoundary ctx.graph (ctx.radius j)
        ((relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ : Finset (Fin n)) :
          Set (Fin n))
        (pieceRows ctx.graph ctx.kind ctx.σ
          (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
          ctx.r0 init j) s := by
    rw [pieceRows, pieceRound, ite_eq_left (Finset.mem_coe.mpr hs), region]
    rfl
  rw [step]
  exact pieceBoundary_localRuns ctx.graph (ctx.radius j) order _ _ s posA sortA posB sortB old layer

end static

section count
variable {n : ℕ}

@[expose] public noncomputable def layerCount (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  open Classical in
  ∑ p ∈ Finset.univ.filter
      (fun p : Fin L.count ↦ L.Large (ctx.Δ ^ 2) p ∧ L.Retained ctx.graph ctx.Δ p),
    ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)).card

public theorem StaticData74.sum_card_piece_inter_bd (L : StaticData74 n) :
    ∑ p : Fin L.count, (L.piece p ∩ L.bd).card = L.bd.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := L.pieceOf) (s := L.bd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card ?_
  ext v
  simp [StaticData74.mem_piece, and_comm]

public theorem StaticData74.bd_card_le (L : StaticData74 n) : L.bd.card ≤ L.B := by
  unfold StaticData74.bd
  exact Finset.card_image_le.trans (by simp)

public theorem Section74Context.radius_injective (ctx : Section74Context n) :
    Function.Injective ctx.radius := by
  intro a b h
  unfold Section74Context.radius at h
  omega

public theorem layerCount_sum_le (ctx : Section74Context n) (L : StaticData74 n)
    (J : Finset ℕ) : ∑ j ∈ J, layerCount ctx L j ≤ L.bd.card * n ∧
      ∑ j ∈ J, layerCount ctx L j ≤ L.B * n := by
  classical
  set R : Fin L.count → Finset (Fin n) :=
    fun p ↦ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ with hR
  set S := Finset.univ.filter
      (fun p : Fin L.count ↦ L.Large (ctx.Δ ^ 2) p ∧ L.Retained ctx.graph ctx.Δ p)
  have unfoldJ : ∑ j ∈ J, layerCount ctx L j =
      ∑ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd, ∑ j ∈ J,
        (boundaryInsertions ctx.graph (ctx.radius j) s (R p)).card := by
    unfold layerCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr ?_ fun p _ ↦ Finset.sum_comm
    ext p
    simp [S]
  have perPiece : ∀ p, ∑ s ∈ L.piece p ∩ L.bd, ∑ j ∈ J,
      (boundaryInsertions ctx.graph (ctx.radius j) s (R p)).card ≤
        (L.piece p ∩ L.bd).card * n := by
    intro p
    have imageSum : ∀ s, ∑ j ∈ J, (boundaryInsertions ctx.graph (ctx.radius j) s (R p)).card =
        ∑ r ∈ J.image ctx.radius, (boundaryInsertions ctx.graph r s (R p)).card := fun s ↦
      (Finset.sum_image (f := fun r ↦ (boundaryInsertions ctx.graph r s (R p)).card)
        fun a _ b _ h ↦ ctx.radius_injective h).symm
    simp only [imageSum]
    refine (boundaryInsertionCount_all_le ctx.graph (L.piece p ∩ L.bd) (R p)
      (J.image ctx.radius)).trans ?_
    exact Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  have first : ∑ j ∈ J, layerCount ctx L j ≤ L.bd.card * n := by
    rw [unfoldJ]
    calc _ ≤ ∑ p ∈ S, (L.piece p ∩ L.bd).card * n := Finset.sum_le_sum fun p _ ↦ perPiece p
      _ ≤ ∑ p : Fin L.count, (L.piece p ∩ L.bd).card * n :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = L.bd.card * n := by rw [← Finset.sum_mul, L.sum_card_piece_inter_bd]
  exact ⟨first, first.trans (Nat.mul_le_mul_right _ L.bd_card_le)⟩

end count

#print axioms localRank_injOn
#print axioms mem_boundaryInsertions
#print axioms layer_eq_localRanks
#print axioms layerPositions_card
#print axioms layerPositions_lt
#print axioms pieceBoundary_localRuns
#print axioms runSet_unitRuns
#print axioms unionRuns_nil_left
#print axioms layerRuns_spec
#print axioms pieceBoundary_layerRuns
#print axioms pieceRows_boundary_localRuns
#print axioms StaticData74.sum_card_piece_inter_bd
#print axioms StaticData74.bd_card_le
#print axioms Section74Context.radius_injective
#print axioms layerCount_sum_le

end BaselineAudit
