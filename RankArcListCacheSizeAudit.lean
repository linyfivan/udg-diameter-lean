module

public import RankArcListCacheAudit
public import RankArcTreePieceCapAudit
public import Layout74Audit

namespace BaselineAudit

open Set

@[expose] public def RankArcNodeDominated (a b : RankArcCacheNode) : Prop :=
  ∀ mode : RankArcFieldMode, arcFieldPieceCount (mode.field a) ≤ arcFieldPieceCount (mode.field b)

@[expose] public def RankArcTreeDominated :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth →
      RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf a, .leaf b => RankArcNodeDominated a b
  | _, .branch a la ca, .branch b lb cb =>
    RankArcNodeDominated a b ∧ la = lb ∧
      ∀ (i : Fin (la + 1)) (j : Fin (lb + 1)), i.val = j.val → RankArcTreeDominated (ca i) (cb j)

public theorem RankArcNodeDominated.pieceCount_le {a b : RankArcCacheNode}
    (h : RankArcNodeDominated a b) : a.pieceCount ≤ b.pieceCount := by
  have o := h .own
  have c := h .cover
  have t := h .hit
  simp only [RankArcFieldMode.field] at o c t
  unfold RankArcCacheNode.pieceCount
  omega

public theorem RankArcTreeDominated.root :
    ∀ {depth : ℕ} {l c : RankThresholdTree RankArcCacheNode depth},
      RankArcTreeDominated l c → RankArcNodeDominated l.rootValue c.rootValue
  | _, .leaf _, .leaf _, h => h
  | _, .branch _ _ _, .branch _ _ _, h => h.1

public theorem RankArcTreeDominated.pieceCap {cap : ℕ} :
    ∀ {depth : ℕ} {l c : RankThresholdTree RankArcCacheNode depth},
      RankArcTreeDominated l c → RankArcTreePieceCap cap c → RankArcTreePieceCap cap l
  | _, .leaf _, .leaf _, h, capped => (RankArcNodeDominated.pieceCount_le h).trans capped
  | _, .branch _ la _, .branch _ lb _, h, capped =>
    ⟨(RankArcNodeDominated.pieceCount_le h.1).trans capped.1, fun i ↦
      RankArcTreeDominated.pieceCap (h.2.2 i ⟨i.val, by have := i.isLt; have := h.2.1; omega⟩ rfl)
        (capped.2 _)⟩

private theorem layerSum_le_aux (weight weight' : RankArcCacheNode → ℕ)
    (mono : ∀ a b, RankArcNodeDominated a b → weight a ≤ weight' b) :
    ∀ (level : ℕ) {depth : ℕ} (l c : RankThresholdTree RankArcCacheNode depth),
      RankArcTreeDominated l c → rankArcLayerSum weight level l ≤ rankArcLayerSum weight' level c
  | 0, _, _, _, h => mono _ _ (RankArcTreeDominated.root h)
  | _ + 1, _, .leaf _, .leaf _, _ => Nat.le_refl 0
  | level + 1, _, .branch _ _ ca, .branch _ _ cb, h => by
    obtain ⟨-, rfl, children⟩ := h
    exact Finset.sum_le_sum fun i _ ↦
      layerSum_le_aux weight weight' mono level (ca i) (cb i) (children i i rfl)

public theorem RankArcTreeDominated.layerSum_le {depth : ℕ}
    {l c : RankThresholdTree RankArcCacheNode depth} (h : RankArcTreeDominated l c)
    (weight weight' : RankArcCacheNode → ℕ)
    (mono : ∀ a b, RankArcNodeDominated a b → weight a ≤ weight' b) (level : ℕ) :
    rankArcLayerSum weight level l ≤ rankArcLayerSum weight' level c :=
  layerSum_le_aux weight weight' mono level l c h

public theorem RankArcTreeDominated.totalPieces_le {depth : ℕ}
    {l c : RankThresholdTree RankArcCacheNode depth} (h : RankArcTreeDominated l c) :
    rankArcCacheTotalPieces l ≤ rankArcCacheTotalPieces c :=
  Finset.sum_le_sum fun level _ ↦
    h.layerSum_le _ _ (fun _ _ d ↦ RankArcNodeDominated.pieceCount_le d) level

@[expose] public noncomputable def rankArcCacheNodeCount {depth : ℕ}
    (cache : RankThresholdTree RankArcCacheNode depth) : ℕ :=
  ∑ i ∈ Finset.range (depth + 1), rankArcLayerSum (fun _ ↦ 1) i cache

public theorem buildRankArcCacheList_dominated {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    RankArcTreeDominated (buildRankArcCacheList start stop center R lo hi tree recs)
      (buildRankArcCache start stop center R lo hi tree records) := by
  induction tree generalizing recs records with
  | leaf interval =>
    exact buildRankArcCacheList_root_dominated start stop center R lo hi positive (.leaf interval)
      recs records same full
  | branch interval last children ih =>
    have root := buildRankArcCacheList_root_dominated start stop center R lo hi positive
      (.branch interval last children) recs records same full
    refine ⟨root, rfl, fun i j eq ↦ ?_⟩
    obtain rfl : i = j := Fin.ext eq
    exact ih i _ _ (childBlockList_mem same start stop interval (children i).block)
      (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)

public theorem buildRankArcCacheList_layerNodes_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (level : ℕ) :
    rankArcLayerSum (fun _ ↦ 1) level (buildRankArcCacheList start stop center R lo hi tree recs) =
      rankArcLayerSum (fun _ ↦ 1) level (buildRankArcCache start stop center R lo hi tree records) := by
  induction tree generalizing recs records level with
  | leaf interval => cases level <;> rfl
  | branch interval last children ih =>
    cases level with
    | zero => rfl
    | succ level =>
      exact Finset.sum_congr rfl fun i _ ↦ ih i _ _ level

public theorem buildRankArcCacheList_pieceCap_of {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) {cap : ℕ}
    (capped : RankArcTreePieceCap cap (buildRankArcCache start stop center R lo hi tree records)) :
    RankArcTreePieceCap cap (buildRankArcCacheList start stop center R lo hi tree recs) :=
  (buildRankArcCacheList_dominated start stop center R lo hi positive tree recs records same full).pieceCap
    capped

public theorem buildRankArcCacheList_pieceCap_canonical {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    RankArcTreePieceCap
      (rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi tree records))
      (buildRankArcCacheList start stop center R lo hi tree recs) :=
  buildRankArcCacheList_pieceCap_of start stop center R lo hi positive tree recs records same full
    (rankArcCacheTotalPieces_caps _)

public theorem buildRankArcCacheList_totalPieces_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi tree recs) ≤
      rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi tree records) :=
  (buildRankArcCacheList_dominated start stop center R lo hi positive tree recs records same full).totalPieces_le

public theorem foldl_mergeArcFieldMax_spec {ι : Type*} (R lo hi : ℝ)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ) :
    ∀ (l : List ι) (acc : Option (List (ℝ × (ℝ × ℝ)))) (A : ℝ → WithTop ℝ),
      arcFieldRepresents R lo hi acc A → (∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i)) →
      arcFieldRepresents R lo hi ((l.map F).foldl (mergeArcFieldMax R lo) acc)
        (fun x ↦ l.foldl (fun b i ↦ max b (V i x)) (A x))
  | [], _, _, av, _ => av
  | i :: l, acc, A, av, sound => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_mergeArcFieldMax_spec R lo hi F V l _ _
      (mergeArcFieldMax_spec R lo hi acc (F i) A (V i) av (sound i (by simp)))
      (fun j mem ↦ sound j (by simp [mem]))

public theorem foldl_mergeArcFieldMin_spec {ι : Type*} (R lo hi : ℝ)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ) :
    ∀ (l : List ι) (acc : Option (List (ℝ × (ℝ × ℝ)))) (A : ℝ → WithTop ℝ),
      arcFieldRepresents R lo hi acc A → (∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i)) →
      arcFieldRepresents R lo hi ((l.map F).foldl (mergeArcFieldMin R lo) acc)
        (fun x ↦ l.foldl (fun b i ↦ min b (V i x)) (A x))
  | [], _, _, av, _ => av
  | i :: l, acc, A, av, sound => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_mergeArcFieldMin_spec R lo hi F V l _ _
      (mergeArcFieldMin_spec R lo hi acc (F i) A (V i) av (sound i (by simp))).1
      (fun j mem ↦ sound j (by simp [mem]))

public theorem foldArcChildMax_take_one (R lo : ℝ) (first : Option (List (ℝ × (ℝ × ℝ))))
    (rest : List (Option (List (ℝ × (ℝ × ℝ))))) :
    foldArcChildMax R lo ((first :: rest).take 1) = first := by
  simp [foldArcChildMax]

public theorem foldArcChildMax_take_succ (R lo : ℝ) (first : Option (List (ℝ × (ℝ × ℝ))))
    (rest : List (Option (List (ℝ × (ℝ × ℝ))))) {k : ℕ} (h : k < rest.length) :
    foldArcChildMax R lo ((first :: rest).take (k + 1 + 1)) =
      mergeArcFieldMax R lo (foldArcChildMax R lo ((first :: rest).take (k + 1))) rest[k] := by
  simp only [List.take_succ_cons, foldArcChildMax]
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append]
  rfl

public theorem foldArcChildMin_take_zero (R lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ))))) :
    foldArcChildMin R lo (fs.take 0) = none := by
  simp [foldArcChildMin]

public theorem foldArcChildMin_take_succ (R lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ)))))
    {k : ℕ} (h : k < fs.length) :
    foldArcChildMin R lo (fs.take (k + 1)) =
      mergeArcFieldMin R lo (foldArcChildMin R lo (fs.take k)) fs[k] := by
  unfold foldArcChildMin
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append]
  rfl

public theorem foldArcChildMax_pieceCount_le {ι : Type*} [DecidableEq ι] (R lo hi : ℝ)
    (positive : lo < hi) (l : List ι) (F : ι → Option (List (ℝ × (ℝ × ℝ))))
    (V : ι → ℝ → WithTop ℝ) (sound : ∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i))
    (chains : ∀ i ∈ l, ∀ p, F i = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    arcFieldPieceCount (foldArcChildMax R lo (l.map F)) ≤
      arcChainSizeBound (∑ i ∈ l.toFinset, arcFieldPieceCount (F i)) := by
  by_cases empty : l = []
  · subst empty
    simp [foldArcChildMax, arcFieldPieceCount]
  · have nonempty : l.toFinset.Nonempty :=
      ⟨l.head empty, List.mem_toFinset.mpr (List.head_mem empty)⟩
    have sound' : ∀ i ∈ l.toFinset, arcFieldRepresents R lo hi (F i) (V i) :=
      fun i mem ↦ sound i (List.mem_toFinset.mp mem)
    have fold := foldArcChildMax_spec R lo hi l l.toFinset (fun i ↦ List.mem_toFinset.symm)
      nonempty F V sound'
    have agg : arcFieldRepresents R lo hi (aggregateArcChildFields false R lo hi l.toFinset F)
        (fun x ↦ l.toFinset.sup' nonempty (fun i ↦ V i x)) :=
      aggregateArcChildFields_spec false R lo hi positive l.toFinset nonempty F V sound'
    have chain := foldArcChildMax_isChain R lo (l.map F) (by
      intro f fmem
      obtain ⟨i, imem, rfl⟩ := List.mem_map.mp fmem
      exact chains i imem)
    exact (arcFieldPieceCount_le_of_same_target fold agg chain).trans
      (aggregateArcChildFields_size false R lo hi positive l.toFinset F V sound')

public theorem foldArcChildMin_pieceCount_le {ι : Type*} [DecidableEq ι] (R lo hi : ℝ)
    (positive : lo < hi) (l : List ι) (F : ι → Option (List (ℝ × (ℝ × ℝ))))
    (V : ι → ℝ → WithTop ℝ) (sound : ∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i))
    (chains : ∀ i ∈ l, ∀ p, F i = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    arcFieldPieceCount (foldArcChildMin R lo (l.map F)) ≤
      arcChainSizeBound (∑ i ∈ l.toFinset, arcFieldPieceCount (F i)) := by
  by_cases empty : l = []
  · subst empty
    simp [foldArcChildMin, arcFieldPieceCount]
  · have nonempty : l.toFinset.Nonempty :=
      ⟨l.head empty, List.mem_toFinset.mpr (List.head_mem empty)⟩
    have sound' : ∀ i ∈ l.toFinset, arcFieldRepresents R lo hi (F i) (V i) :=
      fun i mem ↦ sound i (List.mem_toFinset.mp mem)
    have fold := foldArcChildMin_spec R lo hi l l.toFinset (fun i ↦ List.mem_toFinset.symm)
      nonempty F V sound'
    have agg : arcFieldRepresents R lo hi (aggregateArcChildFields true R lo hi l.toFinset F)
        (fun x ↦ l.toFinset.inf' nonempty (fun i ↦ V i x)) :=
      aggregateArcChildFields_spec true R lo hi positive l.toFinset nonempty F V sound'
    have chain := foldArcChildMin_isChain R lo (l.map F) (by
      intro f fmem
      obtain ⟨i, imem, rfl⟩ := List.mem_map.mp fmem
      exact chains i imem)
    exact (arcFieldPieceCount_le_of_same_target fold agg chain).trans
      (aggregateArcChildFields_size true R lo hi positive l.toFinset F V sound')

@[expose] public noncomputable def rankArcCoverAcc (R lo : ℝ) {depth last : ℕ}
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) (k : ℕ) :
    Option (List (ℝ × (ℝ × ℝ))) :=
  foldArcChildMax R lo (((List.finRange (last + 1)).map fun i ↦ (children i).rootValue.cover).take k)

@[expose] public noncomputable def rankArcHitAcc (R lo : ℝ) {depth last : ℕ}
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) (k : ℕ) :
    Option (List (ℝ × (ℝ × ℝ))) :=
  foldArcChildMin R lo (((List.finRange (last + 1)).map fun i ↦ (children i).rootValue.hit).take k)

public theorem rankArcCoverAcc_full (R lo : ℝ) {depth last : ℕ}
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) :
    rankArcCoverAcc R lo children (last + 1) =
      foldArcChildMax R lo ((List.finRange (last + 1)).map fun i ↦ (children i).rootValue.cover) := by
  unfold rankArcCoverAcc
  rw [List.take_of_length_le (by simp)]

public theorem rankArcHitAcc_full (R lo : ℝ) {depth last : ℕ}
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) :
    rankArcHitAcc R lo children (last + 1) =
      foldArcChildMin R lo ((List.finRange (last + 1)).map fun i ↦ (children i).rootValue.hit) := by
  unfold rankArcHitAcc
  rw [List.take_of_length_le (by simp)]

public theorem RankArcTreeFieldsValid.rootValid {R left right : ℝ} {depth : ℕ}
    {t : RankThresholdTree RankArcCacheNode depth} (valid : RankArcTreeFieldsValid R left right t) :
    RankArcNodeFieldsValid R left right t.rootValue := by
  cases t with
  | leaf node => exact valid
  | branch node last children => exact valid.1

public theorem rankArcChildFolds_le {R lo hi : ℝ} (positive : lo < hi) {depth last : ℕ}
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth)
    (valid : ∀ i, RankArcNodeFieldsValid R lo hi (children i).rootValue)
    (chain : ∀ i, RankArcNodeFieldsChain (children i).rootValue) (k : ℕ) :
    arcFieldPieceCount (rankArcCoverAcc R lo children k) ≤
        arcChainSizeBound (∑ i, (children i).rootValue.pieceCount) ∧
      arcFieldPieceCount (rankArcHitAcc R lo children k) ≤
        arcChainSizeBound (∑ i, (children i).rootValue.pieceCount) := by
  choose Vc hc using fun i ↦ valid i .cover
  choose Vh hh using fun i ↦ valid i .hit
  have sub (g : Fin (last + 1) → ℕ) (bound : ∀ i, g i ≤ (children i).rootValue.pieceCount) :
      ∑ i ∈ ((List.finRange (last + 1)).take k).toFinset, g i ≤
        ∑ i, (children i).rootValue.pieceCount :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (Finset.sum_le_sum fun i _ ↦ bound i)
  constructor
  · unfold rankArcCoverAcc
    rw [← List.map_take]
    exact (foldArcChildMax_pieceCount_le R lo hi positive _ (fun i ↦ (children i).rootValue.cover) Vc
      (fun i _ ↦ hc i) (fun i _ ↦ chain i .cover)).trans
      (arcChainSizeBound_mono (sub _ fun i ↦ RankArcFieldMode.pieceCount_le .cover _))
  · unfold rankArcHitAcc
    rw [← List.map_take]
    exact (foldArcChildMin_pieceCount_le R lo hi positive _ (fun i ↦ (children i).rootValue.hit) Vh
      (fun i _ ↦ hh i) (fun i _ ↦ chain i .hit)).trans
      (arcChainSizeBound_mono (sub _ fun i ↦ RankArcFieldMode.pieceCount_le .hit _))

@[expose] public def RankArcTreeFoldBound (R lo : ℝ) (bound : ℕ → ℕ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf _ => True
  | _, .branch _ _ children =>
    (∀ k, arcFieldPieceCount (rankArcCoverAcc R lo children k) ≤
        bound (∑ i, (children i).rootValue.pieceCount) ∧
      arcFieldPieceCount (rankArcHitAcc R lo children k) ≤
        bound (∑ i, (children i).rootValue.pieceCount)) ∧
    ∀ i, RankArcTreeFoldBound R lo bound (children i)

public theorem RankArcTreeFoldBound.of_valid {R lo hi : ℝ} (positive : lo < hi) :
    ∀ {depth : ℕ} {T : RankThresholdTree RankArcCacheNode depth},
      RankArcTreeFieldsValid R lo hi T → RankArcTreeFieldsChain T →
      RankArcTreeFoldBound R lo arcChainSizeBound T
  | _, .leaf _, _, _ => trivial
  | _, .branch _ _ children, valid, chain =>
    ⟨rankArcChildFolds_le positive children (fun i ↦ (valid.2 i).rootValid) (fun i ↦ (chain.2 i).root),
      fun i ↦ RankArcTreeFoldBound.of_valid positive (valid.2 i) (chain.2 i)⟩

public theorem RankArcTreeFoldBound.mono {R lo : ℝ} {f g : ℕ → ℕ} :
    ∀ {depth : ℕ} {T : RankThresholdTree RankArcCacheNode depth},
      RankArcTreeFoldBound R lo f T → (∀ k ≤ rankArcCacheTotalPieces T, f k ≤ g k) →
      RankArcTreeFoldBound R lo g T
  | _, .leaf _, _, _ => trivial
  | _, .branch node last children, h, le => by
    have mass : ∑ i, (children i).rootValue.pieceCount ≤
        rankArcCacheTotalPieces (.branch node last children) := by
      unfold rankArcCacheTotalPieces
      exact Finset.single_le_sum
        (f := fun level ↦ rankArcLayerSum RankArcCacheNode.pieceCount level (.branch node last children))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos _)))
    exact ⟨fun k ↦ ⟨(h.1 k).1.trans (le _ mass), (h.1 k).2.trans (le _ mass)⟩,
      fun i ↦ RankArcTreeFoldBound.mono (h.2 i) fun k hk ↦
        le k (hk.trans (rankArcCacheTotalPieces_child_le node children i))⟩

public theorem RankArcTreeFoldBound.of_layers {R lo hi : ℝ} (positive : lo < hi) {bound : ℕ} :
    ∀ {depth : ℕ} {T : RankThresholdTree RankArcCacheNode depth},
      RankArcTreeFieldsValid R lo hi T → RankArcTreeFieldsChain T →
      (∀ m, arcChainSizeBound (rankArcLayerSum RankArcCacheNode.pieceCount (m + 1) T) ≤ bound) →
      RankArcTreeFoldBound R lo (fun _ ↦ bound) T
  | _, .leaf _, _, _, _ => trivial
  | _, .branch _ _ children, valid, chain, layers =>
    have here := rankArcChildFolds_le positive children (fun i ↦ (valid.2 i).rootValid)
      (fun i ↦ (chain.2 i).root)
    ⟨fun k ↦ ⟨(here k).1.trans (layers 0), (here k).2.trans (layers 0)⟩,
      fun i ↦ RankArcTreeFoldBound.of_layers positive (valid.2 i) (chain.2 i) fun m ↦
        (arcChainSizeBound_mono (Finset.single_le_sum
          (f := fun j ↦ rankArcLayerSum RankArcCacheNode.pieceCount (m + 1) (children j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))).trans (layers (m + 1))⟩

public theorem buildRankArcCacheList_foldBound {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    (feasible : ∀ r ∈ recs, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    RankArcTreeFoldBound R lo arcChainSizeBound
      (buildRankArcCacheList start stop center R lo hi tree recs) :=
  RankArcTreeFoldBound.of_valid positive
    (buildRankArcCacheList_fieldsValid start stop center R lo hi positive tree recs feasible)
    (buildRankArcCacheList_fieldsChain start stop center R lo hi tree recs)

private theorem heightLimit_mono : Monotone rankArcHeightLimit := by
  intro a b order
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2
    (Nat.add_le_add_right order 2))) 1

private theorem seed_le_aux {n len fanout depth maxFanout maxDepth : ℕ}
    (size : len ≤ 2 * n + 1) (fanoutFits : fanout ≤ maxFanout) (depthFits : depth ≤ maxDepth)
    (pos : 1 ≤ maxFanout) :
    5 * (n * (1 + 2 * fanout * depth)) + 2 * len ≤
      20 * (n + 2) * maxFanout * (maxDepth + 1) := by
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul_left 2 fanoutFits) depthFits
  have initial := Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left n
    (Nat.add_le_add_left scaled 1))) (Nat.mul_le_mul_left 2 size)
  refine initial.trans ?_
  have atLeast := Nat.mul_le_mul_left n pos
  rw [Nat.mul_one] at atLeast
  rw [show 5 * (n * (1 + 2 * maxFanout * maxDepth)) + 2 * (2 * n + 1) =
    10 * (n * maxFanout * maxDepth) + 9 * n + 2 by ring,
    show 20 * (n + 2) * maxFanout * (maxDepth + 1) =
      20 * (n * maxFanout * maxDepth) + 20 * (n * maxFanout) + 40 * (maxFanout * maxDepth) +
        40 * maxFanout by ring]
  omega

public theorem rankArcSeedPower_le_cap {N len cap : ℕ} (fits : len ≤ 2 * N + 1)
    (capCheck : 20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
      (rankArcHeightLimit (2 * N + 1) + 1)^2 *
      (2 * rankArcGrowthFactor cap)^rankArcHeightLimit (2 * N + 1)) ≤ cap) :
    (5 * (N * (1 + 2 * rankArcFanout len * rankArcDepth len)) + 2 * len) *
      (2 * rankArcGrowthFactor cap) ^ rankArcDepth len ≤ cap := by
  have fPos : 0 < 2 * rankArcGrowthFactor cap := by unfold rankArcGrowthFactor; positivity
  have dLe : rankArcDepth len ≤ rankArcHeightLimit (2 * N + 1) :=
    (rankArcDepth_le_heightLimit len).trans (heightLimit_mono fits)
  have bLe : rankArcFanout len ≤ 2 ^ rankArcHeightLimit (2 * N + 1) :=
    Nat.pow_le_pow_right (by decide) (heightLimit_mono fits)
  have sLe := seed_le_aux fits bLe dLe (Nat.pow_pos (by decide))
  have seedPower := Nat.mul_le_mul sLe (Nat.pow_le_pow_right fPos dLe)
  refine seedPower.trans (le_trans ?_ capCheck)
  have sq : rankArcHeightLimit (2 * N + 1) + 1 ≤ (rankArcHeightLimit (2 * N + 1) + 1) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  calc 20 * (N + 2) * 2 ^ rankArcHeightLimit (2 * N + 1) * (rankArcHeightLimit (2 * N + 1) + 1) *
        (2 * rankArcGrowthFactor cap) ^ rankArcHeightLimit (2 * N + 1)
      = 20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) * (rankArcHeightLimit (2 * N + 1) + 1) *
        (2 * rankArcGrowthFactor cap) ^ rankArcHeightLimit (2 * N + 1)) := by ring
    _ ≤ _ := by gcongr

public theorem rankArcLayerSum_eq_zero (weight : RankArcCacheNode → ℕ) :
    ∀ {depth : ℕ} (t : RankThresholdTree RankArcCacheNode depth) (level : ℕ), depth < level →
      rankArcLayerSum weight level t = 0
  | _, .leaf _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, .leaf _, _ + 1, _ => rfl
  | _, .branch _ _ _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, .branch _ _ children, level + 1, h =>
    Finset.sum_eq_zero fun i _ ↦ rankArcLayerSum_eq_zero weight (children i) level (by omega)

public theorem buildRankArcCacheList_layers_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len cap : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1)
    (capCheck : 20 * (records.card + 2) * (2 ^ rankArcHeightLimit (2 * records.card + 1) *
      (rankArcHeightLimit (2 * records.card + 1) + 1)^2 *
      (2 * rankArcGrowthFactor cap)^rankArcHeightLimit (2 * records.card + 1)) ≤ cap) (m : ℕ) :
    arcChainSizeBound (rankArcLayerSum RankArcCacheNode.pieceCount (m + 1)
      (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs)) ≤ cap := by
  let b := rankArcFanout len
  let d := rankArcDepth len
  let tree := canonicalRankLayout b d 0 len
  let f := 2 * rankArcGrowthFactor cap
  let seed := 5 * (records.card * (1 + 2 * b * d)) + 2 * len
  have fPos : 0 < f := by unfold f rankArcGrowthFactor; positivity
  have bPos : 0 < b := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have capacity : len ≤ b ^ d := rankArcParameters_fit len
  have layout := canonicalRankLayout_valid b d 0 len bPos nonempty capacity
  have branching := canonicalRankLayout_disjointFanout b d 0 len bPos nonempty capacity
  have eq : tree.block.2 - tree.block.1 = len := by
    dsimp [tree]
    rw [canonicalRankLayout_block]
    simp
  have seedPow : seed * f ^ d ≤ cap := rankArcSeedPower_le_cap fits capCheck
  have seedPos : 1 ≤ seed := by dsimp [seed]; omega
  have growth := buildRankArcCache_cappedGrowth start stop center R lo hi positive tree layout
    branching records sourcePositive full cap (by rw [eq]; exact seedPow)
  have layer := (buildRankArcCacheList_dominated start stop center R lo hi positive tree recs records
    same full).layerSum_le _ _ (fun _ _ h ↦ RankArcNodeDominated.pieceCount_le h) (m + 1)
  by_cases deep : m + 1 ≤ d
  · let j := d - (m + 1)
    have g := growth j (Nat.sub_le _ _)
    have cancel : d - j = m + 1 := by omega
    change rankArcLayerSum RankArcCacheNode.pieceCount (d - j)
        (buildRankArcCache start stop center R lo hi tree records) ≤
      (5 * (records.card * (1 + 2 * b * d)) + 2 * (tree.block.2 - tree.block.1)) * f ^ j at g
    rw [cancel, eq] at g
    let x := rankArcLayerSum RankArcCacheNode.pieceCount (m + 1)
      (buildRankArcCacheList start stop center R lo hi tree recs)
    have xS : x ≤ seed * f ^ j := layer.trans g
    have jd : j + 1 ≤ d := by omega
    have powLe : seed * f ^ (j + 1) ≤ seed * f ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right fPos jd)
    have Spos : 1 ≤ seed * f ^ j := Nat.mul_le_mul seedPos (Nat.one_le_pow _ _ fPos)
    have xCap : x ≤ cap :=
      xS.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right fPos (by omega))).trans seedPow)
    have digits : Nat.clog 2 (2 * x + 1) ≤ Nat.clog 2 (2 * cap + 1) :=
      Nat.clog_mono_right 2 (by omega)
    have fEq : f = 16 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2 := by
      dsimp [f]; unfold rankArcGrowthFactor; ring
    change arcChainSizeBound x ≤ cap
    calc arcChainSizeBound x ≤ 4 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2 * (x + 1) :=
          arcChainSizeBound_le digits
      _ ≤ 4 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2 * (2 * (seed * f ^ j)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (seed * f ^ j) * (16 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2) := by
          rw [show 4 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2 * (2 * (seed * f ^ j)) =
            (seed * f ^ j) * (8 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2) by ring]
          exact Nat.mul_le_mul_left _ (by omega)
      _ = seed * f ^ (j + 1) := by rw [← fEq, pow_succ]; ring
      _ ≤ seed * f ^ d := powLe
      _ ≤ cap := seedPow
  · have zero := rankArcLayerSum_eq_zero RankArcCacheNode.pieceCount
      (buildRankArcCacheList start stop center R lo hi tree recs) (m + 1) (by omega)
    change arcChainSizeBound (rankArcLayerSum RankArcCacheNode.pieceCount (m + 1)
      (buildRankArcCacheList start stop center R lo hi tree recs)) ≤ cap
    rw [zero]
    have one : arcChainSizeBound 0 = 1 := by simp [arcChainSizeBound]
    rw [one]
    exact (Nat.mul_le_mul seedPos (Nat.one_le_pow _ _ fPos)).trans seedPow

public theorem buildRankArcCacheList_explicit_size {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1) :
    rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) ≤
      rankArcExplicitCap records.card :=
  (buildRankArcCacheList_totalPieces_le start stop center R lo hi positive _ recs records same full).trans
    (canonicalRankArcCache_explicit_size records start stop center R lo hi positive sourcePositive full
      nonempty fits)

public theorem buildRankArcCacheList_pieceCap_explicit {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1) :
    RankArcTreePieceCap (rankArcExplicitCap records.card)
      (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) :=
  buildRankArcCacheList_pieceCap_of start stop center R lo hi positive _ recs records same full
    ((rankArcCacheTotalPieces_caps _).mono
      (canonicalRankArcCache_explicit_size records start stop center R lo hi positive sourcePositive
        full nonempty fits))

public theorem buildRankArcCacheList_nodeCount_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (recs : List A) {len : ℕ} (nonempty : 0 < len) :
    rankArcCacheNodeCount (buildRankArcCacheList start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) ≤
      (rankArcDepth len + 1) * len := by
  let b := rankArcFanout len
  let d := rankArcDepth len
  let tree := canonicalRankLayout b d 0 len
  have bPos : 0 < b := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have capacity : len ≤ b ^ d := rankArcParameters_fit len
  have layout := canonicalRankLayout_valid b d 0 len bPos nonempty capacity
  have branching := canonicalRankLayout_disjointFanout b d 0 len bPos nonempty capacity
  have eq : tree.block.2 - tree.block.1 = len := by
    dsimp [tree]
    rw [canonicalRankLayout_block]
    simp
  unfold rankArcCacheNodeCount
  calc ∑ level ∈ Finset.range (d + 1), rankArcLayerSum (fun _ ↦ 1) level
        (buildRankArcCacheList start stop center R lo hi tree recs)
      = ∑ level ∈ Finset.range (d + 1), rankArcLayerSum (fun _ ↦ 1) level
        (buildRankArcCache start stop center R lo hi tree (∅ : Finset A)) :=
        Finset.sum_congr rfl fun level _ ↦
          buildRankArcCacheList_layerNodes_eq start stop center R lo hi tree recs ∅ level
    _ ≤ ∑ _level ∈ Finset.range (d + 1), len :=
        Finset.sum_le_sum fun level _ ↦
          (buildRankArcCache_layerNodes_le start stop center R lo hi tree layout branching ∅ level).trans_eq eq
    _ = (d + 1) * len := by simp

public theorem rankArcNodes_two_mul_le_cap {N len cap : ℕ} (fits : len ≤ 2 * N + 1)
    (capCheck : 20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
      (rankArcHeightLimit (2 * N + 1) + 1)^2 *
      (2 * rankArcGrowthFactor cap)^rankArcHeightLimit (2 * N + 1)) ≤ cap) :
    2 * ((rankArcDepth len + 1) * len) ≤ cap := by
  have seedPow := rankArcSeedPower_le_cap fits capCheck
  have fTwo : 2 ≤ 2 * rankArcGrowthFactor cap := by
    have : 0 < rankArcGrowthFactor cap := by unfold rankArcGrowthFactor; positivity
    omega
  have pow : rankArcDepth len + 1 ≤ (2 * rankArcGrowthFactor cap) ^ rankArcDepth len :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left fTwo _)
  refine le_trans ?_ seedPow
  calc 2 * ((rankArcDepth len + 1) * len) = (2 * len) * (rankArcDepth len + 1) := by ring
    _ ≤ (5 * (N * (1 + 2 * rankArcFanout len * rankArcDepth len)) + 2 * len) *
        (2 * rankArcGrowthFactor cap) ^ rankArcDepth len := Nat.mul_le_mul (by omega) pow

public theorem buildRankArcCacheList_foldCap {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1) :
    RankArcTreeFoldBound R lo (fun _ ↦ rankArcExplicitCap records.card)
      (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) :=
  RankArcTreeFoldBound.of_layers positive
    (buildRankArcCacheList_fieldsValid start stop center R lo hi positive _ recs
      (fun r mem ↦ full r ((same r).mp mem)))
    (buildRankArcCacheList_fieldsChain start stop center R lo hi _ recs)
    (buildRankArcCacheList_layers_le start stop center R lo hi positive recs records same
      sourcePositive full nonempty fits (rankArcExplicitCap_capCheck records.card))

public theorem buildRankArcCacheList_foldPoly {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1) :
    RankArcTreeFoldBound R lo
      (fun k ↦ 4 * (Nat.clog 2 (2 * rankArcExplicitCap records.card + 1) + 1) ^ 2 * (k + 1))
      (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) := by
  have total := buildRankArcCacheList_explicit_size start stop center R lo hi positive recs records
    same sourcePositive full nonempty fits
  refine (buildRankArcCacheList_foldBound start stop center R lo hi positive _ recs
    (fun r mem ↦ full r ((same r).mp mem))).mono fun k hk ↦ arcChainSizeBound_le ?_
  exact Nat.clog_mono_right 2 (by omega)

public theorem buildRankArcCacheList_cacheCells {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (recs : List A) (records : Finset A) (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len n : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1)
    (count : 2 * records.card ≤ n ^ 2 + 3 * n) :
    let cache := buildRankArcCacheList start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs
    3 * rankArcCacheTotalPieces cache + 14 * rankArcCacheNodeCount cache ≤
        10 * rankArcExplicitCap records.card ∧
      16 * rankArcExplicitCap records.card ≤ cacheCells n := by
  have pieces := buildRankArcCacheList_explicit_size start stop center R lo hi positive recs records
    same sourcePositive full nonempty fits
  have nodes := buildRankArcCacheList_nodeCount_le start stop center R lo hi recs nonempty
  have two := rankArcNodes_two_mul_le_cap (len := len) fits (rankArcExplicitCap_capCheck records.card)
  exact ⟨by omega, sixteen_rankArcExplicitCap_le count⟩

public theorem rankArcExplicitCap_merge_fits {n M : ℕ} (count : 2 * M ≤ n ^ 2 + 3 * n) :
    256 * rankArcExplicitCap M ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have lam : Nat.clog 2 (2 * M + 3) ≤ 2 * Nat.clog 2 (n + 2) := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_mul']
    nlinarith [Nat.pow_le_pow_left nP 2]
  rw [seg_eq, ← pow_mul]
  unfold rankArcExplicitCap
  calc 256 * 2 ^ (16 * Nat.clog 2 (2 * M + 3) + 48) = 2 ^ (16 * Nat.clog 2 (2 * M + 3) + 56) := by
        ring
    _ ≤ 2 ^ (Nat.clog 2 (n + 2) * 88) := Nat.pow_le_pow_right (by norm_num) (by omega)

public theorem rankArcExplicitCap_le_mergeUnit {n M : ℕ} (count : 2 * M ≤ n ^ 2 + 3 * n) :
    rankArcExplicitCap M ≤ seg n / 32 :=
  (Nat.le_div_iff_mul_le (by norm_num)).mpr (by have := rankArcExplicitCap_merge_fits count; omega)

public theorem cache74_build_fits {n M len m : ℕ} (count : 2 * M ≤ n ^ 2 + 3 * n)
    (lenFit : len ≤ 2 * M + 1) (owned : m ≤ M) :
    8 * (3 * (rankArcDepth len + 1) * len + rankArcDepth len + 1) ≤ seg n ∧
    4 * (4 * M * (1 + 2 * rankArcFanout len * rankArcDepth len)) ≤ seg n ∧
    8 * ((Nat.clog 2 m + 1) * 2 ^ Nat.clog 2 m) ≤ seg n ∧
    4 * (9 * Nat.clog 2 m * 2 ^ Nat.clog 2 m + 3 * 2 ^ Nat.clog 2 m) ≤ seg n ∧
    8 * (2 * m + 1) ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ (2 * Nat.clog 2 (n + 2)) := ⟨_, rfl⟩
  have Qsq : Q = (2 ^ Nat.clog 2 (n + 2)) ^ 2 := by rw [hQ, pow_mul']
  have big : n ^ 2 + 3 * n + 3 ≤ Q := by rw [Qsq]; nlinarith [Nat.pow_le_pow_left nP 2]
  have four : 4 ≤ Q := by rw [Qsq]; nlinarith [Nat.pow_le_pow_left nP 2]
  have segQ : seg n = Q ^ 44 := by rw [seg_eq, Qsq]; ring
  have room : 256 * Q ^ 4 ≤ seg n := by
    rw [segQ]
    have a : 256 ≤ Q ^ 40 :=
      le_trans (by norm_num : 256 ≤ 4 ^ 40) (Nat.pow_le_pow_left four 40)
    calc 256 * Q ^ 4 ≤ Q ^ 40 * Q ^ 4 := Nat.mul_le_mul_right _ a
      _ = Q ^ 44 := by rw [← pow_add]
  have MQ : M ≤ Q := by omega
  have lenQ : len ≤ Q := by omega
  have mQ : m ≤ Q := by omega
  have dLen : rankArcDepth len ≤ len :=
    (Nat.clog_le_iff_le_pow (rankArcFanout_pos len)).mpr
      ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (rankArcFanout_pos len) len))
  have dQ : rankArcDepth len ≤ Q := dLen.trans lenQ
  have bQ : rankArcFanout len ≤ 2 * Q := by
    have clogLe : Nat.clog 2 (len + 2) ≤ 2 * Nat.clog 2 (n + 2) :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by rw [← hQ]; omega)
    have sq := Nat.sqrt_le_self (Nat.clog 2 (len + 2))
    unfold rankArcFanout rankArcHeightLimit
    calc 2 ^ (Nat.sqrt (Nat.clog 2 (len + 2)) + 1) ≤ 2 ^ (2 * Nat.clog 2 (n + 2) + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * Q := by rw [hQ, pow_succ]; ring
  have DQ : Nat.clog 2 m ≤ 2 * Nat.clog 2 (n + 2) :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by rw [← hQ]; exact mQ)
  have NQ : 2 ^ Nat.clog 2 m ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by norm_num) DQ
  have DN : Nat.clog 2 m ≤ Q := (Nat.lt_two_pow_self).le.trans NQ
  have q1 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have q2 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have q3 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have q0 : 1 ≤ Q ^ 4 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 8 * (3 * (rankArcDepth len + 1) * len + rankArcDepth len + 1)
        ≤ 8 * (3 * (Q + 1) * Q + Q + 1) := by gcongr
      _ ≤ 256 * Q ^ 4 := by nlinarith
      _ ≤ seg n := room
  · calc 4 * (4 * M * (1 + 2 * rankArcFanout len * rankArcDepth len))
        ≤ 4 * (4 * Q * (1 + 2 * (2 * Q) * Q)) := by gcongr
      _ ≤ 256 * Q ^ 4 := by nlinarith
      _ ≤ seg n := room
  · calc 8 * ((Nat.clog 2 m + 1) * 2 ^ Nat.clog 2 m) ≤ 8 * ((Q + 1) * Q) := by gcongr
      _ ≤ 256 * Q ^ 4 := by nlinarith
      _ ≤ seg n := room
  · calc 4 * (9 * Nat.clog 2 m * 2 ^ Nat.clog 2 m + 3 * 2 ^ Nat.clog 2 m)
        ≤ 4 * (9 * Q * Q + 3 * Q) := by gcongr
      _ ≤ 256 * Q ^ 4 := by nlinarith
      _ ≤ seg n := room
  · calc 8 * (2 * m + 1) ≤ 8 * (2 * Q + 1) := by gcongr
      _ ≤ 256 * Q ^ 4 := by nlinarith
      _ ≤ seg n := room

public theorem rankArcListCache74_size {M n len : ℕ} (start stop : Fin M → ℕ)
    (center : Fin M → ℝ × ℝ) (R left right : ℝ) (positive : left < right)
    (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1)^2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) (count : 2 * M ≤ n ^ 2 + 3 * n) :
    let cache := buildRankArcCacheList start stop center R left right
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)
    let cap := rankArcExplicitCap M
    RankArcTreePieceCap cap cache ∧
    rankArcCacheTotalPieces cache ≤ cap ∧
    rankArcCacheNodeCount cache ≤ (rankArcDepth len + 1) * len ∧
    2 * ((rankArcDepth len + 1) * len) ≤ cap ∧
    3 * rankArcCacheTotalPieces cache + 14 * rankArcCacheNodeCount cache ≤ 10 * cap ∧
    16 * cap ≤ cacheCells n ∧
    RankArcTreeFoldBound R left (fun _ ↦ cap) cache ∧
    RankArcTreeFoldBound R left
      (fun k ↦ 4 * (Nat.clog 2 (2 * cap + 1) + 1) ^ 2 * (k + 1)) cache ∧
    256 * cap ≤ seg n := by
  have card : (Finset.univ : Finset (Fin M)).card = M := by simp
  have same : ∀ r, r ∈ List.finRange M ↔ r ∈ (Finset.univ : Finset (Fin M)) := fun r ↦ by simp
  have sp : ∀ r ∈ (Finset.univ : Finset (Fin M)), start r < stop r := fun r _ ↦ proper r
  have fl : ∀ r ∈ (Finset.univ : Finset (Fin M)), ∀ x ∈ Icc left right,
      0 ≤ R - (x - (center r).1)^2 := fun r _ ↦ full r
  have fits : len ≤ 2 * (Finset.univ : Finset (Fin M)).card + 1 := by rw [card]; exact lenFit
  have count' : 2 * (Finset.univ : Finset (Fin M)).card ≤ n ^ 2 + 3 * n := by rw [card]; exact count
  have capEq : rankArcExplicitCap (Finset.univ : Finset (Fin M)).card = rankArcExplicitCap M := by
    rw [card]
  have capPiece := buildRankArcCacheList_pieceCap_explicit start stop center R left right positive
    _ _ same sp fl lenPos fits
  have total := buildRankArcCacheList_explicit_size start stop center R left right positive
    _ _ same sp fl lenPos fits
  have nodes := buildRankArcCacheList_nodeCount_le start stop center R left right
    (List.finRange M) lenPos
  have two := rankArcNodes_two_mul_le_cap (len := len) lenFit (rankArcExplicitCap_capCheck M)
  have cells := buildRankArcCacheList_cacheCells start stop center R left right positive
    _ _ same sp fl lenPos fits count'
  have fold := buildRankArcCacheList_foldCap start stop center R left right positive
    _ _ same sp fl lenPos fits
  have poly := buildRankArcCacheList_foldPoly start stop center R left right positive
    _ _ same sp fl lenPos fits
  rw [capEq] at capPiece total cells fold poly
  exact ⟨capPiece, total, nodes, two, cells.1, cells.2, fold, poly, rankArcExplicitCap_merge_fits count⟩

#print axioms RankArcNodeDominated.pieceCount_le
#print axioms RankArcTreeDominated.root
#print axioms RankArcTreeDominated.pieceCap
#print axioms RankArcTreeDominated.layerSum_le
#print axioms RankArcTreeDominated.totalPieces_le
#print axioms buildRankArcCacheList_dominated
#print axioms buildRankArcCacheList_layerNodes_eq
#print axioms buildRankArcCacheList_pieceCap_of
#print axioms buildRankArcCacheList_pieceCap_canonical
#print axioms buildRankArcCacheList_totalPieces_le
#print axioms foldl_mergeArcFieldMax_spec
#print axioms foldl_mergeArcFieldMin_spec
#print axioms foldArcChildMax_take_one
#print axioms foldArcChildMax_take_succ
#print axioms foldArcChildMin_take_zero
#print axioms foldArcChildMin_take_succ
#print axioms foldArcChildMax_pieceCount_le
#print axioms foldArcChildMin_pieceCount_le
#print axioms rankArcCoverAcc_full
#print axioms rankArcHitAcc_full
#print axioms RankArcTreeFieldsValid.rootValid
#print axioms rankArcChildFolds_le
#print axioms RankArcTreeFoldBound.of_valid
#print axioms RankArcTreeFoldBound.mono
#print axioms RankArcTreeFoldBound.of_layers
#print axioms buildRankArcCacheList_foldBound
#print axioms rankArcSeedPower_le_cap
#print axioms rankArcLayerSum_eq_zero
#print axioms buildRankArcCacheList_layers_le
#print axioms buildRankArcCacheList_explicit_size
#print axioms buildRankArcCacheList_pieceCap_explicit
#print axioms buildRankArcCacheList_nodeCount_le
#print axioms rankArcNodes_two_mul_le_cap
#print axioms buildRankArcCacheList_foldCap
#print axioms buildRankArcCacheList_foldPoly
#print axioms buildRankArcCacheList_cacheCells
#print axioms rankArcExplicitCap_merge_fits
#print axioms rankArcExplicitCap_le_mergeUnit
#print axioms cache74_build_fits
#print axioms rankArcListCache74_size

end BaselineAudit
