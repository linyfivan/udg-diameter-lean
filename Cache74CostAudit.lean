module

public import Cache74UpAudit
public import RankArcListCacheSizeAudit
public import QueryUniformConstAudit
public import RankArcGrowthArithmeticAudit

namespace BaselineAudit

open Filter Set

@[expose] public def cacheParams74Cost (len : ℕ) : ℕ :=
  36 * Nat.clog 2 (len + 2) + 67 * rankArcHeightLimit len + 73

@[expose] public def cacheDownNodeCost {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) : ℕ :=
  750 * ((x.ownCount start stop + 1) * (Nat.clog 2 (x.ownCount start stop) + 1)) +
    150 * (x.entries.length * (x.childCount start stop + 1)) +
    150 * (x.childCount start stop + 1)

@[expose] public noncomputable def cacheBuild74Cost (K : ℕ) {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (len : ℕ) (recs : List A) : ℕ :=
  cacheParams74Cost len +
    ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).map
      (cacheDownNodeCost start stop)).sum +
    ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).map
      (rankArcFlatUpCost start stop center R lo hi)).sum +
    K * ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).length + 1)

@[expose] public def cbDownBound (M len : ℕ) : ℕ :=
  750 * (Nat.clog 2 M + 1) *
      (M * (1 + 2 * rankArcFanout len * rankArcDepth len) + (rankArcDepth len + 1) * len) +
    150 * ((1 + rankArcFanout len) * (M * (1 + 2 * rankArcFanout len * rankArcDepth len))) +
    300 * ((rankArcDepth len + 1) * len)

@[expose] public def cbUpBound (M len P : ℕ) : ℕ :=
  (988 * rankArcFanout len + 1400) *
      (4 * (Nat.clog 2 (2 * rankArcExplicitCap M + 1) + 1) ^ 2 *
        (P + (rankArcDepth len + 1) * len)) +
    1894 * P + (360 * rankArcFanout len + 1060) * ((rankArcDepth len + 1) * len)

@[expose] public def cbStepBound (K M len P : ℕ) : ℕ :=
  cacheParams74Cost len + cbDownBound M len + cbUpBound M len P +
    K * ((rankArcDepth len + 1) * len + 1)

@[expose] public def cbMultiplier (N : ℕ) : ℕ :=
  2 ^ rankArcHeightLimit (2 * N + 1) * (rankArcHeightLimit (2 * N + 1) + 1) ^ 1 *
    (16 * (Nat.clog 2 (2 * (N + 2) ^ 4 + 1) + 1) ^ 2) ^ rankArcHeightLimit (2 * N + 1)

private theorem sum_map_affine {α : Type*} (l : List α) (f g₁ g₂ g₃ : α → ℕ) (a b c e : ℕ)
    (le : ∀ x ∈ l, f x ≤ a * g₁ x + b * g₂ x + c * g₃ x + e) :
    (l.map f).sum ≤ a * (l.map g₁).sum + b * (l.map g₂).sum + c * (l.map g₃).sum + e * l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hy := le y List.mem_cons_self
    have hl := ih fun x m ↦ le x (List.mem_cons_of_mem _ m)
    nlinarith

private theorem sum_map_succ {α : Type*} (l : List α) (g : α → ℕ) :
    (l.map fun x ↦ g x + 1).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private theorem sum_two_le {α : Type*} (l : List α) (f g h : α → ℕ)
    (le : ∀ x ∈ l, f x + g x ≤ h x) : (l.map f).sum + (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hy := le y List.mem_cons_self
    have hl := ih fun x m ↦ le x (List.mem_cons_of_mem _ m)
    omega

private theorem sum_flatMap_map {α : Type*} (kids : α → List α) (g : α → ℕ) :
    ∀ l : List α, ((l.flatMap kids).map g).sum = (l.map fun x ↦ ((kids x).map g).sum).sum
  | [] => by simp
  | a :: t => by
    simp [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_map kids g t]

private theorem sum_range_getD {α : Type*} (f : α → ℕ) (d : α) :
    ∀ fs : List α, ∑ j ∈ Finset.range fs.length, f (fs.getD j d) = (fs.map f).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD f d t, Nat.add_comm]

public theorem foldPrefixCost_le
    (agg : List (Option (List (ℝ × (ℝ × ℝ)))) → Option (List (ℝ × (ℝ × ℝ))))
    (fs : List (Option (List (ℝ × (ℝ × ℝ))))) {B : ℕ}
    (hB : ∀ j, arcFieldPieceCount (agg (fs.take j)) ≤ B) :
    foldPrefixCost agg fs ≤ 494 * (fs.length * B + (fs.map arcFieldPieceCount).sum) := by
  unfold foldPrefixCost
  calc ∑ j ∈ Finset.range fs.length,
        494 * (arcFieldPieceCount (agg (fs.take j)) + arcFieldPieceCount (fs.getD j none))
      ≤ ∑ j ∈ Finset.range fs.length, 494 * (B + arcFieldPieceCount (fs.getD j none)) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Nat.add_le_add_right (hB j) _)
    _ = 494 * (fs.length * B +
          ∑ j ∈ Finset.range fs.length, arcFieldPieceCount (fs.getD j none)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul]
    _ = _ := by rw [sum_range_getD]

section flat
variable {A : Type*} (start stop : A → ℕ)

public theorem flat_entries_le {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ∀ x ∈ rankRouteFlat start stop tree recs, x.entries.length ≤ recs.length :=
  bfsForest_invariant _ (fun x : RankRouteNode A ↦ x.entries.length ≤ recs.length)
    (fun x hx y mem ↦ by
      rw [rankRouteKids_entries start stop mem]
      exact (List.length_filter_le _ _).trans hx) _ _ (by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      exact le_rfl)

public theorem flat_childCount_le {fanout depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (branching : tree.disjointFanout fanout) (recs : List A) :
    ∀ x ∈ rankRouteFlat start stop tree recs, x.childCount start stop ≤ fanout := by
  have inv : ∀ x ∈ rankRouteFlat start stop tree recs, x.tree.disjointFanout fanout :=
    bfsForest_invariant _ (fun x : RankRouteNode A ↦ x.tree.disjointFanout fanout)
      (by
        rintro ⟨h, t, es⟩ hx y mem
        cases t with
        | leaf _ => simp [rankRouteKids] at mem
        | branch p last ch =>
          simp only [rankRouteKids, List.mem_map] at mem
          obtain ⟨i, _, rfl⟩ := mem
          exact hx.2.1 i) _ _ (by
        intro x mem
        obtain rfl := List.mem_singleton.mp mem
        exact branching)
  intro x mem
  have hx := inv x mem
  obtain ⟨h, t, es⟩ := x
  cases t with
  | leaf _ => simp [RankRouteNode.childCount, rankRouteKids]
  | branch p last ch =>
    have := hx.1
    simpa [RankRouteNode.childCount, rankRouteKids] using this

end flat

public theorem cacheDownNodeCost_le {A : Type*} (start stop : A → ℕ) {M : ℕ} (x : RankRouteNode A)
    (own : x.ownCount start stop ≤ M) :
    cacheDownNodeCost start stop x ≤
      750 * (Nat.clog 2 M + 1) * (x.ownCount start stop + 1) +
        150 * (x.entries.length * (1 + x.childCount start stop)) +
        150 * (x.childCount start stop + 1) + 0 := by
  unfold cacheDownNodeCost
  have hD := Nat.clog_mono_right 2 own
  have h1 : (x.ownCount start stop + 1) * (Nat.clog 2 (x.ownCount start stop) + 1) ≤
      (Nat.clog 2 M + 1) * (x.ownCount start stop + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_comm 1 (x.childCount start stop)]
  nlinarith

public theorem cacheDown74_sum_le {A : Type*} (start stop : A → ℕ) (recs : List A) {len : ℕ}
    (lenPos : 0 < len) (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).map
      (cacheDownNodeCost start stop)).sum ≤ cbDownBound recs.length len := by
  have bPos : 0 < rankArcFanout len := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have capacity : len ≤ rankArcFanout len ^ rankArcDepth len := rankArcParameters_fit len
  have entries := flat_entries_le start stop
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs
  have node : ∀ x ∈ rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs,
      cacheDownNodeCost start stop x ≤
        750 * (Nat.clog 2 recs.length + 1) * (x.ownCount start stop + 1) +
          150 * (x.entries.length * (1 + x.childCount start stop)) +
          150 * (x.childCount start stop + 1) + 0 := fun x mem ↦
    cacheDownNodeCost_le start stop x ((x.ownCount_le start stop).trans (entries x mem))
  have sum := sum_map_affine _ (cacheDownNodeCost start stop)
    (fun x ↦ x.ownCount start stop + 1) (fun x ↦ x.entries.length * (1 + x.childCount start stop))
    (fun x ↦ x.childCount start stop + 1) _ _ _ _ node
  have own := rankArcFlat_ownCount_le start stop bPos lenPos capacity recs positive
  have scan := rankArcFlat_scan_le start stop bPos lenPos capacity recs positive
  have kids : ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).map
      fun x ↦ x.childCount start stop + 1).sum + 1 =
      2 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).length :=
    rankRouteFlat_childCount_sum start stop _ recs
  have nodes := rankArcFlatNodes_length_le start stop recs lenPos
  have own' := Nat.mul_le_mul_left (750 * (Nat.clog 2 recs.length + 1))
    (own.trans (Nat.add_le_add_left nodes _))
  unfold cbDownBound
  omega

section up
variable {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ)

@[expose] public noncomputable def flatKidPieces (x : RankRouteNode A) : ℕ :=
  ((rankRouteKids start stop x).map fun y ↦ (y.value start stop center R lo hi).pieceCount).sum

public theorem foldBound_kids {bound : ℕ → ℕ} {x : RankRouteNode A}
    (hx : RankArcTreeFoldBound R lo bound (x.cache start stop center R lo hi)) :
    ∀ y ∈ rankRouteKids start stop x,
      RankArcTreeFoldBound R lo bound (y.cache start stop center R lo hi) := by
  obtain ⟨h, tr, es⟩ := x
  cases tr with
  | leaf interval => simp [rankRouteKids]
  | branch interval last ch =>
    intro y mem
    simp only [rankRouteKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    exact hx.2 i

public theorem foldBound_flat {bound : ℕ → ℕ} {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A)
    (root : RankArcTreeFoldBound R lo bound (buildRankArcCacheList start stop center R lo hi tree recs)) :
    ∀ x ∈ rankRouteFlat start stop tree recs,
      RankArcTreeFoldBound R lo bound (x.cache start stop center R lo hi) :=
  bfsForest_invariant _
    (fun x : RankRouteNode A ↦ RankArcTreeFoldBound R lo bound (x.cache start stop center R lo hi))
    (fun _ hx ↦ foldBound_kids start stop center R lo hi hx) _ _ (by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      exact root)

public theorem flatFold_le {bound : ℕ → ℕ} {x : RankRouteNode A}
    (hx : RankArcTreeFoldBound R lo bound (x.cache start stop center R lo hi)) (j : ℕ) :
    arcFieldPieceCount (foldArcChildMax R lo ((upCoverFields start stop center R lo hi x).take j)) ≤
        bound (flatKidPieces start stop center R lo hi x) ∧
      arcFieldPieceCount (foldArcChildMin R lo ((upHitFields start stop center R lo hi x).take j)) ≤
        bound (flatKidPieces start stop center R lo hi x) := by
  obtain ⟨h, tr, es⟩ := x
  cases tr with
  | leaf interval =>
    simp [upCoverFields, upHitFields, rankRouteKids, foldArcChildMax, foldArcChildMin,
      arcFieldPieceCount]
  | branch interval last ch =>
    obtain ⟨f, -⟩ := hx
    have eC : upCoverFields start stop center R lo hi ⟨_, .branch interval last ch, es⟩ =
        (List.finRange (last + 1)).map fun i ↦ (buildRankArcCacheList start stop center R lo hi
          (ch i) (childBlockList es start stop interval (ch i).block)).rootValue.cover := by
      simp only [upCoverFields, rankRouteKids, List.map_map]
      rfl
    have eH : upHitFields start stop center R lo hi ⟨_, .branch interval last ch, es⟩ =
        (List.finRange (last + 1)).map fun i ↦ (buildRankArcCacheList start stop center R lo hi
          (ch i) (childBlockList es start stop interval (ch i).block)).rootValue.hit := by
      simp only [upHitFields, rankRouteKids, List.map_map]
      rfl
    have eK : flatKidPieces start stop center R lo hi ⟨_, .branch interval last ch, es⟩ =
        ∑ i, (buildRankArcCacheList start stop center R lo hi
          (ch i) (childBlockList es start stop interval (ch i).block)).rootValue.pieceCount := by
      rw [Fin.sum_univ_def]
      simp only [flatKidPieces, rankRouteKids, List.map_map]
      rfl
    rw [eC, eH, eK]
    exact ⟨(f j).1, (f j).2⟩

public theorem upNodeCost_le {U b : ℕ} {x : RankRouteNode A}
    (hx : RankArcTreeFoldBound R lo (fun k ↦ U * (k + 1)) (x.cache start stop center R lo hi))
    (hc : x.childCount start stop ≤ b) :
    rankArcFlatUpCost start stop center R lo hi x ≤
      (988 * b + 1400) * U * (flatKidPieces start stop center R lo hi x + 1) +
        494 * flatKidPieces start stop center R lo hi x +
        1400 * (x.value start stop center R lo hi).pieceCount + (360 * b + 1060) + 0 := by
  have fold := flatFold_le start stop center R lo hi hx
  have pC := foldPrefixCost_le (foldArcChildMax R lo) (upCoverFields start stop center R lo hi x)
    (B := U * (flatKidPieces start stop center R lo hi x + 1)) (fun j ↦ (fold j).1)
  have pH := foldPrefixCost_le (foldArcChildMin R lo) (upHitFields start stop center R lo hi x)
    (B := U * (flatKidPieces start stop center R lo hi x + 1)) (fun j ↦ (fold j).2)
  rw [upCoverFields_length] at pC
  rw [upHitFields_length] at pH
  have fullC : arcFieldPieceCount (foldArcChildMax R lo (upCoverFields start stop center R lo hi x)) ≤
      U * (flatKidPieces start stop center R lo hi x + 1) := by
    have := (fold (upCoverFields start stop center R lo hi x).length).1
    rwa [List.take_length] at this
  have fullH : arcFieldPieceCount (foldArcChildMin R lo (upHitFields start stop center R lo hi x)) ≤
      U * (flatKidPieces start stop center R lo hi x + 1) := by
    have := (fold (upHitFields start stop center R lo hi x).length).2
    rwa [List.take_length] at this
  have own : arcFieldPieceCount (x.value start stop center R lo hi).own ≤
      (x.value start stop center R lo hi).pieceCount := by
    unfold RankArcCacheNode.pieceCount
    omega
  have kids : ((upCoverFields start stop center R lo hi x).map arcFieldPieceCount).sum +
      ((upHitFields start stop center R lo hi x).map arcFieldPieceCount).sum ≤
      flatKidPieces start stop center R lo hi x := by
    simp only [upCoverFields, upHitFields, List.map_map, flatKidPieces]
    exact sum_two_le _ _ _ _ fun y _ ↦ by
      simp only [Function.comp_apply, RankArcCacheNode.pieceCount]
      omega
  have cost : rankArcFlatUpCost start stop center R lo hi x =
      foldPrefixCost (foldArcChildMax R lo) (upCoverFields start stop center R lo hi x) +
        foldPrefixCost (foldArcChildMin R lo) (upHitFields start stop center R lo hi x) +
        700 * (2 * arcFieldPieceCount (x.value start stop center R lo hi).own +
          arcFieldPieceCount (foldArcChildMax R lo (upCoverFields start stop center R lo hi x)) +
          arcFieldPieceCount (foldArcChildMin R lo (upHitFields start stop center R lo hi x))) +
        360 * ((upCoverFields start stop center R lo hi x).length + 1) + 700 := rfl
  have cB := Nat.mul_le_mul_right (U * (flatKidPieces start stop center R lo hi x + 1)) hc
  rw [cost, upCoverFields_length]
  nlinarith

public theorem flatKidPieces_sum_le {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) :
    ((rankRouteFlat start stop tree recs).map (flatKidPieces start stop center R lo hi)).sum ≤
      rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi tree recs) := by
  rw [← rankRouteFlat_totalPieces start stop center R lo hi tree recs]
  have cons := rankRouteFlat_eq_cons start stop tree recs
  have eq := sum_flatMap_map (rankRouteKids start stop)
    (fun y ↦ (y.value start stop center R lo hi).pieceCount) (rankRouteFlat start stop tree recs)
  calc ((rankRouteFlat start stop tree recs).map (flatKidPieces start stop center R lo hi)).sum
      = (((rankRouteFlat start stop tree recs).flatMap (rankRouteKids start stop)).map
          fun y ↦ (y.value start stop center R lo hi).pieceCount).sum := eq.symm
    _ ≤ (((⟨depth, tree, recs⟩ : RankRouteNode A) ::
          (rankRouteFlat start stop tree recs).flatMap (rankRouteKids start stop)).map
          fun y ↦ (y.value start stop center R lo hi).pieceCount).sum := by simp
    _ = _ := by rw [← cons]

end up

public theorem cacheUp74_sum_le {M len : ℕ} (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ)
    (R lo hi : ℝ) (positive : lo < hi) (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center i).1) ^ 2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) :
    ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len (List.finRange M)).map
      (rankArcFlatUpCost start stop center R lo hi)).sum ≤
      cbUpBound M len (rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M))) := by
  have bPos : 0 < rankArcFanout len := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have capacity : len ≤ rankArcFanout len ^ rankArcDepth len := rankArcParameters_fit len
  have card : (Finset.univ : Finset (Fin M)).card = M := by simp
  have poly := buildRankArcCacheList_foldPoly start stop center R lo hi positive (List.finRange M)
    Finset.univ (fun r ↦ by simp) (fun r _ ↦ proper r) (fun r _ ↦ full r) lenPos
    (by rw [card]; exact lenFit)
  rw [card] at poly
  have flatBound := foldBound_flat start stop center R lo hi
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M) poly
  have kidsLe := flat_childCount_le start stop
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
    (canonicalRankLayout_disjointFanout _ _ 0 len bPos lenPos capacity) (List.finRange M)
  have node : ∀ x ∈ rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M),
      rankArcFlatUpCost start stop center R lo hi x ≤
        (988 * rankArcFanout len + 1400) *
            (4 * (Nat.clog 2 (2 * rankArcExplicitCap M + 1) + 1) ^ 2) *
          (flatKidPieces start stop center R lo hi x + 1) +
        494 * flatKidPieces start stop center R lo hi x +
        1400 * (x.value start stop center R lo hi).pieceCount +
        (360 * rankArcFanout len + 1060) := fun x mem ↦
    upNodeCost_le start stop center R lo hi (flatBound x mem) (kidsLe x mem)
  have sum := sum_map_affine _ (rankArcFlatUpCost start stop center R lo hi)
    (fun x ↦ flatKidPieces start stop center R lo hi x + 1)
    (flatKidPieces start stop center R lo hi)
    (fun x ↦ (x.value start stop center R lo hi).pieceCount) _ _ _ _ node
  rw [sum_map_succ] at sum
  have kp := flatKidPieces_sum_le start stop center R lo hi
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)
  have total := rankRouteFlat_totalPieces start stop center R lo hi
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)
  have nodes := rankArcFlatNodes_length_le start stop (List.finRange M) lenPos
  have first := Nat.mul_le_mul_left ((988 * rankArcFanout len + 1400) *
      (4 * (Nat.clog 2 (2 * rankArcExplicitCap M + 1) + 1) ^ 2)) (Nat.add_le_add kp nodes)
  have last := Nat.mul_le_mul_left (360 * rankArcFanout len + 1060) nodes
  have kp' := Nat.mul_le_mul_left 494 kp
  unfold cbUpBound
  unfold rankArcFlatNodes at sum nodes last first ⊢
  rw [← Nat.mul_assoc]
  omega

public theorem cacheBuild74Cost_le (K : ℕ) {M len : ℕ} (start stop : Fin M → ℕ)
    (center : Fin M → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi) (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center i).1) ^ 2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) :
    cacheBuild74Cost K start stop center R lo hi len (List.finRange M) ≤
      cbStepBound K M len (rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M))) := by
  have down := cacheDown74_sum_le start stop (List.finRange M) lenPos (fun r _ ↦ proper r)
  rw [List.length_finRange] at down
  have up := cacheUp74_sum_le start stop center R lo hi positive proper full lenPos lenFit
  have nodes := rankArcFlatNodes_length_le start stop (List.finRange M) lenPos
  have ovh := Nat.mul_le_mul_left K (Nat.add_le_add_right nodes 1)
  unfold cacheBuild74Cost cbStepBound
  omega

private theorem step_arith (K M P b d ℓ c1 hl Λ Z W nodes : ℕ) (hZ : 1 ≤ Z) (hW : 1 ≤ W)
    (hb : b ≤ Z) (hd : d ≤ Z) (hℓ : ℓ + 1 ≤ Z) (hc1 : c1 ≤ Z) (hhl : hl ≤ Z)
    (hΛ : Λ + 1 ≤ 51 * Z) (hM : M ≤ W) (hP : P ≤ W) (hn : nodes ≤ 2 * (Z * W)) :
    36 * c1 + 67 * hl + 73 +
        (750 * (ℓ + 1) * (M * (1 + 2 * b * d) + nodes) +
          150 * ((1 + b) * (M * (1 + 2 * b * d))) + 300 * nodes) +
        ((988 * b + 1400) * (4 * (Λ + 1) ^ 2 * (P + nodes)) + 1894 * P +
          (360 * b + 1060) * nodes) +
        K * (nodes + 1) ≤
      (100000000 + 3 * K) * Z ^ 4 * W := by
  have z0 : W ≤ Z ^ 4 * W := Nat.le_mul_of_pos_left W (pow_pos (by omega : 0 < Z) 4)
  have z1 : Z * W ≤ Z ^ 4 * W := by
    have h : Z ^ 1 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
    rw [pow_one] at h
    exact Nat.mul_le_mul_right W h
  have z2 : Z ^ 2 * W ≤ Z ^ 4 * W := Nat.mul_le_mul_right W (Nat.pow_le_pow_right hZ (by norm_num))
  have z3 : Z ^ 3 * W ≤ Z ^ 4 * W := Nat.mul_le_mul_right W (Nat.pow_le_pow_right hZ (by norm_num))
  have zW : Z ≤ Z * W := Nat.le_mul_of_pos_right Z hW
  have t1 : 36 * c1 + 67 * hl + 73 ≤ 176 * (Z ^ 4 * W) := by omega
  have t2 : 750 * (ℓ + 1) * (M * (1 + 2 * b * d) + nodes) ≤
      750 * Z * (W * (1 + 2 * Z * Z) + 2 * (Z * W)) := by gcongr
  have e2 : 750 * Z * (W * (1 + 2 * Z * Z) + 2 * (Z * W)) =
      750 * (Z * W) + 1500 * (Z ^ 3 * W) + 1500 * (Z ^ 2 * W) := by ring
  have t3 : 150 * ((1 + b) * (M * (1 + 2 * b * d))) ≤ 150 * ((1 + Z) * (W * (1 + 2 * Z * Z))) := by
    gcongr
  have e3 : 150 * ((1 + Z) * (W * (1 + 2 * Z * Z))) =
      150 * W + 300 * (Z ^ 2 * W) + 150 * (Z * W) + 300 * (Z ^ 3 * W) := by ring
  have t5 : (988 * b + 1400) * (4 * (Λ + 1) ^ 2 * (P + nodes)) ≤
      (988 * Z + 1400) * (4 * (51 * Z) ^ 2 * (W + 2 * (Z * W))) := by gcongr
  have e5 : (988 * Z + 1400) * (4 * (51 * Z) ^ 2 * (W + 2 * (Z * W))) =
      20558304 * (Z ^ 4 * W) + 39410352 * (Z ^ 3 * W) + 14565600 * (Z ^ 2 * W) := by ring
  have t6 : 1894 * P + (360 * b + 1060) * nodes ≤ 1894 * W + (360 * Z + 1060) * (2 * (Z * W)) := by
    gcongr
  have e6 : 1894 * W + (360 * Z + 1060) * (2 * (Z * W)) =
      1894 * W + 720 * (Z ^ 2 * W) + 2120 * (Z * W) := by ring
  have t7 : K * (nodes + 1) ≤ K * (3 * (Z ^ 4 * W)) := Nat.mul_le_mul_left K (by omega)
  have goal : (100000000 + 3 * K) * Z ^ 4 * W = 100000000 * (Z ^ 4 * W) + K * (3 * (Z ^ 4 * W)) := by
    ring
  rw [goal]
  omega

public theorem cbStepBound_le_mult {K M len P N : ℕ} (hM : M ≤ N)
    (lenFit : len ≤ 2 * M + 1) :
    cbStepBound K M len P ≤ (100000000 + 3 * K) * cbMultiplier N ^ 4 * (P + M + 1) := by
  obtain ⟨L, hL⟩ : ∃ L, L = rankArcHeightLimit (2 * N + 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Nat.clog 2 (2 * (N + 2) ^ 4 + 1) := ⟨_, rfl⟩
  have hl_le : rankArcHeightLimit len ≤ L := by
    rw [hL]
    exact Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2 (by omega : len + 2 ≤ 2 * N + 1 + 2))) 1
  have L1 : 1 ≤ L := by rw [hL]; unfold rankArcHeightLimit; omega
  have bT : rankArcFanout len ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hl_le
  have dL : rankArcDepth len ≤ L := (rankArcDepth_le_heightLimit len).trans hl_le
  have big : N + 2 ≤ (N + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have ℓD : Nat.clog 2 M ≤ D := by rw [hD]; exact Nat.clog_mono_right 2 (by omega)
  have c1D : Nat.clog 2 (len + 2) ≤ D := by rw [hD]; exact Nat.clog_mono_right 2 (by omega)
  have lamD : Nat.clog 2 (2 * M + 3) ≤ D := by rw [hD]; exact Nat.clog_mono_right 2 (by omega)
  have ΛD : Nat.clog 2 (2 * rankArcExplicitCap M + 1) ≤ 16 * Nat.clog 2 (2 * M + 3) + 50 := by
    apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    unfold rankArcExplicitCap
    have pos := Nat.two_pow_pos (16 * Nat.clog 2 (2 * M + 3) + 48)
    have e : 2 ^ (16 * Nat.clog 2 (2 * M + 3) + 50) = 4 * 2 ^ (16 * Nat.clog 2 (2 * M + 3) + 48) := by
      ring
    omega
  have T1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have TZ : 2 ^ L ≤ 2 ^ L * (L + 1) * (D + 1) := by
    calc 2 ^ L = 2 ^ L * 1 * 1 := by ring
      _ ≤ 2 ^ L * (L + 1) * (D + 1) := by gcongr <;> omega
  have LZ : L + 1 ≤ 2 ^ L * (L + 1) * (D + 1) := by
    calc L + 1 = 1 * (L + 1) * 1 := by ring
      _ ≤ 2 ^ L * (L + 1) * (D + 1) := by gcongr; omega
  have DZ : D + 1 ≤ 2 ^ L * (L + 1) * (D + 1) := by
    calc D + 1 = 1 * 1 * (D + 1) := by ring
      _ ≤ 2 ^ L * (L + 1) * (D + 1) := by gcongr; omega
  have nodesLe : (rankArcDepth len + 1) * len ≤ 2 * ((2 ^ L * (L + 1) * (D + 1)) * (P + M + 1)) := by
    calc (rankArcDepth len + 1) * len ≤ (2 ^ L * (L + 1) * (D + 1)) * (2 * (P + M + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have arith := step_arith K M P (rankArcFanout len) (rankArcDepth len) (Nat.clog 2 M)
    (Nat.clog 2 (len + 2)) (rankArcHeightLimit len) (Nat.clog 2 (2 * rankArcExplicitCap M + 1))
    (2 ^ L * (L + 1) * (D + 1)) (P + M + 1) ((rankArcDepth len + 1) * len)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) nodesLe
  have Dpow : D + 1 ≤ (16 * (D + 1) ^ 2) ^ L := by
    have sq : D + 1 ≤ (D + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    calc D + 1 ≤ 16 * (D + 1) ^ 2 := by omega
      _ = (16 * (D + 1) ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (16 * (D + 1) ^ 2) ^ L := Nat.pow_le_pow_right (by positivity) L1
  have Zm : 2 ^ L * (L + 1) * (D + 1) ≤ cbMultiplier N := by
    unfold cbMultiplier
    rw [← hL, ← hD, pow_one]
    exact Nat.mul_le_mul_left _ Dpow
  calc cbStepBound K M len P ≤ (100000000 + 3 * K) * (2 ^ L * (L + 1) * (D + 1)) ^ 4 * (P + M + 1) :=
        arith
    _ ≤ (100000000 + 3 * K) * cbMultiplier N ^ 4 * (P + M + 1) := by gcongr

public theorem cbMultiplier_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (cbMultiplier N : ℝ) ≤ C * ((N : ℝ) + 2) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (rankArcGrowthMultiplier_eventually_le_size_rpow 1 δ hδ)
  let S : ℝ := ∑ i ∈ Finset.range N₀, (cbMultiplier i : ℝ)
  have Snn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨S + 1, by linarith, fun N ↦ ?_⟩
  have one : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ δ :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hδ.le
  by_cases large : N₀ ≤ N
  · have h : (cbMultiplier N : ℝ) ≤ ((N : ℝ) + 2) ^ δ := hN₀ N large
    nlinarith [mul_nonneg Snn (le_trans zero_le_one one)]
  · have mem : N ∈ Finset.range N₀ := Finset.mem_range.2 (by omega)
    have single : (cbMultiplier N : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun i ↦ (cbMultiplier i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) mem
    nlinarith [mul_nonneg Snn (sub_nonneg.2 one)]

public theorem cbStepBound_linear (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K n M len P : ℕ), 1 ≤ n → M ≤ 3 * n ^ 2 → len ≤ 2 * M + 1 →
      (cbStepBound K M len P : ℝ) ≤
        (100000000 + 3 * (K : ℝ)) * C * (n : ℝ) ^ ε * ((P : ℝ) + M + 1) := by
  obtain ⟨C1, C1pos, h1⟩ := cbMultiplier_uniform (ε / 8) (by positivity)
  refine ⟨(C1 * 5 ^ (ε / 8)) ^ 4, by positivity, ?_⟩
  intro K n M len P hn hM lenFit
  have nat := cbStepBound_le_mult (K := K) (P := P) (N := 3 * n ^ 2) hM lenFit
  have mult := h1 (3 * n ^ 2)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  have base : ((3 * n ^ 2 : ℕ) : ℝ) + 2 ≤ 5 * (n : ℝ) ^ 2 := by push_cast; nlinarith
  have n2 : ((n : ℝ) ^ 2) ^ (ε / 8) = (n : ℝ) ^ (ε / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0]
    congr 1
    push_cast
    ring
  have n4 : ((n : ℝ) ^ (ε / 4)) ^ 4 = (n : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0]
    congr 1
    push_cast
    ring
  have pw : (((3 * n ^ 2 : ℕ) : ℝ) + 2) ^ (ε / 8) ≤ 5 ^ (ε / 8) * (n : ℝ) ^ (ε / 4) := by
    calc _ ≤ (5 * (n : ℝ) ^ 2) ^ (ε / 8) := Real.rpow_le_rpow (by positivity) base (by positivity)
      _ = 5 ^ (ε / 8) * ((n : ℝ) ^ 2) ^ (ε / 8) := Real.mul_rpow (by norm_num) (by positivity)
      _ = 5 ^ (ε / 8) * (n : ℝ) ^ (ε / 4) := by rw [n2]
  have m1 : (cbMultiplier (3 * n ^ 2) : ℝ) ≤ C1 * 5 ^ (ε / 8) * (n : ℝ) ^ (ε / 4) := by
    calc _ ≤ C1 * (((3 * n ^ 2 : ℕ) : ℝ) + 2) ^ (ε / 8) := mult
      _ ≤ C1 * (5 ^ (ε / 8) * (n : ℝ) ^ (ε / 4)) := by gcongr
      _ = _ := by ring
  have m4 : (cbMultiplier (3 * n ^ 2) : ℝ) ^ 4 ≤ (C1 * 5 ^ (ε / 8)) ^ 4 * (n : ℝ) ^ ε := by
    calc _ ≤ (C1 * 5 ^ (ε / 8) * (n : ℝ) ^ (ε / 4)) ^ 4 := by gcongr
      _ = (C1 * 5 ^ (ε / 8)) ^ 4 * ((n : ℝ) ^ (ε / 4)) ^ 4 := by ring
      _ = _ := by rw [n4]
  calc (cbStepBound K M len P : ℝ)
      ≤ (((100000000 + 3 * K) * cbMultiplier (3 * n ^ 2) ^ 4 * (P + M + 1) : ℕ) : ℝ) := by
        exact_mod_cast nat
    _ = (100000000 + 3 * (K : ℝ)) * (cbMultiplier (3 * n ^ 2) : ℝ) ^ 4 * ((P : ℝ) + M + 1) := by
        push_cast
        ring
    _ ≤ (100000000 + 3 * (K : ℝ)) * ((C1 * 5 ^ (ε / 8)) ^ 4 * (n : ℝ) ^ ε) * ((P : ℝ) + M + 1) := by
        gcongr
    _ = _ := by ring

private def cbExtendFin {α : Type*} (M : ℕ) (f : Fin M → α) (d : α) (i : ℕ) : α :=
  if h : i < M then f ⟨i, h⟩ else d

private theorem cbExtendFin_comp {α : Type*} (M : ℕ) (f : Fin M → α) (d : α) :
    cbExtendFin M f d ∘ Fin.val = f := by
  funext i
  simp [cbExtendFin]

private theorem cbExtendFin_lt {α : Type*} {M i : ℕ} (f : Fin M → α) (d : α) (h : i < M) :
    cbExtendFin M f d i = f ⟨i, h⟩ := dite_eq_left h

private theorem cbFinCache_eq {M : ℕ} (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) :
    buildRankArcCacheList (cbExtendFin M start 0) (cbExtendFin M stop 0) (cbExtendFin M center 0)
        R lo hi tree (List.range M) =
      buildRankArcCacheList start stop center R lo hi tree (List.finRange M) := by
  have range : (List.finRange M).map Fin.val = List.range M := List.map_coe_finRange_eq_range
  rw [← range, buildRankArcCacheList_map, cbExtendFin_comp, cbExtendFin_comp, cbExtendFin_comp]

public theorem finListCache_totalPieces_linear (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M n : ℕ), 1 ≤ n → M ≤ 3 * n ^ 2 →
      ∀ (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ) (R left right : ℝ), left < right →
      (∀ i, start i < stop i) →
      (∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2) →
      ∀ len : ℕ, 0 < len → len ≤ 2 * M + 1 →
        (rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) : ℝ) ≤
          C * (n : ℝ) ^ ε * ((M : ℝ) + 1) := by
  obtain ⟨C, Cpos, h⟩ := canonicalRankArcCache_linear_size (A := ℕ) ε hε
  refine ⟨C, Cpos, ?_⟩
  intro M n hn hM start stop center R left right positive proper full len lenPos lenFit
  have card : (Finset.range M).card = M := Finset.card_range M
  have intervals' : ∀ r ∈ Finset.range M, cbExtendFin M start 0 r < cbExtendFin M stop 0 r := by
    intro r mem
    have lt := Finset.mem_range.1 mem
    rw [cbExtendFin_lt _ _ lt, cbExtendFin_lt _ _ lt]
    exact proper _
  have full' : ∀ r ∈ Finset.range M, ∀ x ∈ Icc left right,
      0 ≤ R - (x - (cbExtendFin M center 0 r).1) ^ 2 := by
    intro r mem
    rw [cbExtendFin_lt _ _ (Finset.mem_range.1 mem)]
    exact full _
  have le := buildRankArcCacheList_totalPieces_le (cbExtendFin M start 0) (cbExtendFin M stop 0)
    (cbExtendFin M center 0) R left right positive
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.range M)
    (Finset.range M) (fun r ↦ by simp) full'
  have lin := h n hn (Finset.range M) (by rw [card]; exact hM) (cbExtendFin M start 0)
    (cbExtendFin M stop 0) (cbExtendFin M center 0) R left right positive intervals' full' len lenPos
    (by rw [card]; exact lenFit)
  rw [card] at lin
  rw [cbFinCache_eq] at le
  exact (Nat.cast_le.mpr le).trans lin

public theorem cacheBuild74_linear_steps (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M n : ℕ), 1 ≤ n → M ≤ 3 * n ^ 2 →
      ∀ (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ) (R left right : ℝ), left < right →
      (∀ i, start i < stop i) →
      (∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2) →
      ∀ len : ℕ, 0 < len → len ≤ 2 * M + 1 →
        (cacheBuild74Cost K start stop center R left right len (List.finRange M) : ℝ) ≤
          C * (n : ℝ) ^ ε * ((M : ℝ) + 1) := by
  obtain ⟨CA, CApos, hA⟩ := cbStepBound_linear (ε / 2) (by positivity)
  obtain ⟨CB, CBpos, hB⟩ := finListCache_totalPieces_linear (ε / 2) (by positivity)
  refine ⟨(100000000 + 3 * (K : ℝ)) * CA * (CB + 1), by positivity, ?_⟩
  intro M n hn hM start stop center R left right positive proper full len lenPos lenFit
  have struct := cacheBuild74Cost_le K start stop center R left right positive proper full lenPos lenFit
  have stepB := hA K n M len (rankArcCacheTotalPieces (buildRankArcCacheList start stop center R
    left right (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
    (List.finRange M))) hn hM lenFit
  have pieces := hB M n hn hM start stop center R left right positive proper full len lenPos lenFit
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have aa : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add n0]
    ring_nf
  have M0 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  have inner : ((rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) : ℕ) : ℝ) +
      M + 1 ≤ (CB + 1) * (n : ℝ) ^ (ε / 2) * ((M : ℝ) + 1) := by
    have h2 : (1 : ℝ) * ((M : ℝ) + 1) ≤ (n : ℝ) ^ (ε / 2) * ((M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right a1 M0
    nlinarith
  calc (cacheBuild74Cost K start stop center R left right len (List.finRange M) : ℝ)
      ≤ (cbStepBound K M len (rankArcCacheTotalPieces (buildRankArcCacheList start stop center R
          left right (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
          (List.finRange M))) : ℝ) := by exact_mod_cast struct
    _ ≤ _ := stepB
    _ ≤ (100000000 + 3 * (K : ℝ)) * CA * (n : ℝ) ^ (ε / 2) *
          ((CB + 1) * (n : ℝ) ^ (ε / 2) * ((M : ℝ) + 1)) := by gcongr
    _ = (100000000 + 3 * (K : ℝ)) * CA * (CB + 1) *
          ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((M : ℝ) + 1) := by ring
    _ = _ := by rw [aa]

#print axioms foldPrefixCost_le
#print axioms flat_entries_le
#print axioms flat_childCount_le
#print axioms cacheDownNodeCost_le
#print axioms cacheDown74_sum_le
#print axioms foldBound_kids
#print axioms foldBound_flat
#print axioms flatFold_le
#print axioms upNodeCost_le
#print axioms flatKidPieces_sum_le
#print axioms cacheUp74_sum_le
#print axioms cacheBuild74Cost_le
#print axioms cbStepBound_le_mult
#print axioms cbMultiplier_uniform
#print axioms cbStepBound_linear
#print axioms finListCache_totalPieces_linear
#print axioms cacheBuild74_linear_steps

end BaselineAudit
