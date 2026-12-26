module

public import RankArcListCacheSizeAudit
public import Cache74FoldAudit

namespace BaselineAudit

@[expose] public def bfsForest {α : Type*} (kids : α → List α) : List α → ℕ → List α
  | _, 0 => []
  | F, n + 1 => F ++ bfsForest kids (F.flatMap kids) n

@[expose] public def bfsTree {α : Type*} (kids : α → List α) (height : α → ℕ) (root : α) : List α :=
  bfsForest kids [root] (height root + 1)

@[expose] public def bfsFirstChild {α : Type*} (kids : α → List α) (S : List α) (k : ℕ) : ℕ :=
  ((S.take k).map fun x ↦ (kids x).length).sum + 1

@[expose] public def BfsGraded {α : Type*} (kids : α → List α) (height : α → ℕ) : Prop :=
  ∀ x, ∀ y ∈ kids x, height y + 1 = height x

public theorem bfsForest_flatMap {α : Type*} (kids : α → List α) (n : ℕ) (F : List α) :
    (bfsForest kids F n).flatMap kids = bfsForest kids (F.flatMap kids) n := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    change (F ++ bfsForest kids (F.flatMap kids) n).flatMap kids =
      F.flatMap kids ++ bfsForest kids ((F.flatMap kids).flatMap kids) n
    rw [List.flatMap_append, ih]

private theorem flatMap_height_lt {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) {F : List α} {n : ℕ} (low : ∀ x ∈ F, height x < n + 1) :
    ∀ y ∈ F.flatMap kids, height y < n := by
  intro y mem
  obtain ⟨x, xF, yx⟩ := List.mem_flatMap.mp mem
  have := graded x y yx
  have := low x xF
  omega

public theorem bfsForest_succ_eq {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) :
    ∀ (n : ℕ) (F : List α), (∀ x ∈ F, height x < n) → bfsForest kids F (n + 1) = bfsForest kids F n
  | 0, F, low => by
    have nil : F = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem ↦ by
      have := low x mem
      omega
    subst nil
    rfl
  | n + 1, F, low => by
    change F ++ bfsForest kids (F.flatMap kids) (n + 1) = F ++ bfsForest kids (F.flatMap kids) n
    rw [bfsForest_succ_eq graded n (F.flatMap kids) (flatMap_height_lt graded low)]

private theorem sum_map_flatMap {α : Type*} (kids : α → List α) (T : α → ℕ) (F : List α) :
    ((F.flatMap kids).map T).sum = (F.map fun x ↦ ((kids x).map T).sum).sum := by
  induction F with
  | nil => rfl
  | cons x F ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem sum_map_add_eq {α : Type*} (F : List α) (f g h : α → ℕ) (eq : ∀ x ∈ F, h x = f x + g x) :
    (F.map f).sum + (F.map g).sum = (F.map h).sum := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [eq x List.mem_cons_self, ← ih fun y mem ↦ eq y (List.mem_cons_of_mem _ mem)]
    omega

public theorem bfsForest_sum {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) (g T : α → ℕ)
    (recursive : ∀ x, T x = g x + ((kids x).map T).sum) :
    ∀ (n : ℕ) (F : List α), (∀ x ∈ F, height x < n) →
      ((bfsForest kids F n).map g).sum = (F.map T).sum
  | 0, F, low => by
    have nil : F = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem ↦ by
      have := low x mem
      omega
    subst nil
    rfl
  | n + 1, F, low => by
    change ((F ++ bfsForest kids (F.flatMap kids) n).map g).sum = _
    rw [List.map_append, List.sum_append,
      bfsForest_sum graded g T recursive n (F.flatMap kids) (flatMap_height_lt graded low),
      sum_map_flatMap]
    exact sum_map_add_eq F _ _ _ fun x _ ↦ recursive x

public theorem bfsForest_invariant {α : Type*} (kids : α → List α) (P : α → Prop)
    (step : ∀ x, P x → ∀ y ∈ kids x, P y) :
    ∀ (n : ℕ) (F : List α), (∀ x ∈ F, P x) → ∀ y ∈ bfsForest kids F n, P y
  | 0, _, _, _, mem => by simp [bfsForest] at mem
  | n + 1, F, base, y, mem => by
    rcases List.mem_append.mp mem with inF | inRest
    · exact base y inF
    · refine bfsForest_invariant kids P step n (F.flatMap kids) ?_ y inRest
      intro z zMem
      obtain ⟨x, xF, zx⟩ := List.mem_flatMap.mp zMem
      exact step x (base x xF) z zx

public theorem bfsForest_map {α β : Type*} (kids : α → List α) (kids' : β → List β) (f : α → β)
    (commute : ∀ x, kids' (f x) = (kids x).map f) :
    ∀ (n : ℕ) (F : List α), bfsForest kids' (F.map f) n = (bfsForest kids F n).map f
  | 0, _ => rfl
  | n + 1, F => by
    have flat : (F.map f).flatMap kids' = (F.flatMap kids).map f := by
      induction F with
      | nil => rfl
      | cons x F ih => simp only [List.map_cons, List.flatMap_cons, commute, List.map_append, ih]
    change F.map f ++ bfsForest kids' ((F.map f).flatMap kids') n =
      (F ++ bfsForest kids (F.flatMap kids) n).map f
    rw [flat, bfsForest_map kids kids' f commute n (F.flatMap kids), List.map_append]

private theorem bfsForest_height_le {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) (m : ℕ) :
    ∀ (n : ℕ) (F : List α), (∀ x ∈ F, height x ≤ m) → ∀ y ∈ bfsForest kids F n, height y ≤ m :=
  bfsForest_invariant kids (fun x ↦ height x ≤ m) fun x low y yx ↦ by
    have := graded x y yx
    omega

public theorem bfsForest_pairwise {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) :
    ∀ (n : ℕ) (F : List α) (m : ℕ), (∀ x ∈ F, height x = m) →
      (bfsForest kids F n).Pairwise fun x y ↦ height y ≤ height x
  | 0, _, _, _ => List.Pairwise.nil
  | n + 1, F, m, level => by
    have kidsLevel : ∀ y ∈ F.flatMap kids, height y = m - 1 := by
      intro y mem
      obtain ⟨x, xF, yx⟩ := List.mem_flatMap.mp mem
      have := graded x y yx
      have := level x xF
      omega
    change (F ++ bfsForest kids (F.flatMap kids) n).Pairwise _
    refine List.pairwise_append.mpr ⟨?_, bfsForest_pairwise graded n _ (m - 1) kidsLevel, ?_⟩
    · exact List.pairwise_of_forall_mem_list fun a aF b bF ↦ by rw [level a aF, level b bF]
    · intro a aF b bRest
      have := bfsForest_height_le graded (m - 1) n _ (fun y mem ↦ (kidsLevel y mem).le) b bRest
      have := level a aF
      omega

public theorem bfsTree_eq_cons {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) (root : α) :
    bfsTree kids height root = root :: (bfsTree kids height root).flatMap kids := by
  unfold bfsTree
  rw [bfsForest_flatMap, List.flatMap_singleton,
    bfsForest_succ_eq graded (height root) (kids root) fun y mem ↦ by
      have := graded root y mem
      omega]
  change [root] ++ bfsForest kids ([root].flatMap kids) (height root) = _
  rw [List.flatMap_singleton]
  rfl

public theorem bfsFirstChild_zero {α : Type*} (kids : α → List α) (S : List α) :
    bfsFirstChild kids S 0 = 1 := by
  simp [bfsFirstChild]

public theorem bfsFirstChild_succ {α : Type*} (kids : α → List α) {S : List α} {k : ℕ} {x : α}
    (at_k : S[k]? = some x) :
    bfsFirstChild kids S (k + 1) = bfsFirstChild kids S k + (kids x).length := by
  unfold bfsFirstChild
  rw [List.take_add_one, at_k, List.map_append, List.sum_append]
  simp
  omega

public theorem bfs_children_slice {α : Type*} (kids : α → List α) {S : List α} {root : α}
    (shape : S = root :: S.flatMap kids) {k : ℕ} {x : α} (at_k : S[k]? = some x) :
    (S.drop (bfsFirstChild kids S k)).take (kids x).length = kids x := by
  have lt : k < S.length := (List.getElem?_eq_some_iff.mp at_k).1
  have split : S.drop k = x :: S.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons lt]
    congr
    exact (List.getElem?_eq_some_iff.mp at_k).2
  have flat : S.flatMap kids = (S.take k).flatMap kids ++ (kids x ++ (S.drop (k + 1)).flatMap kids) := by
    conv_lhs => rw [← List.take_append_drop k S]
    rw [List.flatMap_append, split, List.flatMap_cons]
  have drop1 : S.drop (bfsFirstChild kids S k) =
      (S.flatMap kids).drop ((S.take k).map fun x ↦ (kids x).length).sum := by
    unfold bfsFirstChild
    have := congrArg (List.drop (((S.take k).map fun x ↦ (kids x).length).sum + 1)) shape
    rw [this, List.drop_succ_cons]
  rw [drop1, flat, List.drop_left' (by rw [List.length_flatMap]),
    List.take_left' rfl]

public theorem bfs_child_getElem? {α : Type*} (kids : α → List α) {S : List α} {root : α}
    (shape : S = root :: S.flatMap kids) {k c : ℕ} {x : α} (at_k : S[k]? = some x)
    (small : c < (kids x).length) :
    S[bfsFirstChild kids S k + c]? = (kids x)[c]? := by
  have slice := bfs_children_slice kids shape at_k
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt small, slice]

public theorem bfs_length {α : Type*} (kids : α → List α) {S : List α} {root : α}
    (shape : S = root :: S.flatMap kids) :
    (S.map fun x ↦ (kids x).length).sum + 1 = S.length := by
  conv_rhs => rw [shape]
  rw [List.length_cons, List.length_flatMap]

public theorem bfsTree_lt_firstChild {α : Type*} {kids : α → List α} {height : α → ℕ}
    (graded : BfsGraded kids height) (root : α) {k : ℕ} {x : α}
    (at_k : (bfsTree kids height root)[k]? = some x) (hasKids : kids x ≠ []) :
    k < bfsFirstChild kids (bfsTree kids height root) k := by
  set S := bfsTree kids height root with hS
  have shape : S = root :: S.flatMap kids := bfsTree_eq_cons graded root
  have pos : 0 < (kids x).length := List.length_pos_iff.mpr hasKids
  have child := bfs_child_getElem? kids shape at_k pos
  rw [List.getElem?_eq_getElem pos, Nat.add_zero] at child
  set j := bfsFirstChild kids S k
  have yHeight := graded x _ (List.getElem_mem pos)
  obtain ⟨jlt, jEq⟩ := List.getElem?_eq_some_iff.mp child
  obtain ⟨klt, kEq⟩ := List.getElem?_eq_some_iff.mp at_k
  by_contra notLt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt notLt) with less | same
  · have pw : S.Pairwise fun x y ↦ height y ≤ height x :=
      bfsForest_pairwise graded (height root + 1) [root] (height root) (by simp)
    have := List.pairwise_iff_getElem.mp pw j k jlt klt less
    rw [jEq, kEq] at this
    omega
  · have : S[j] = S[k] := by simp only [same]
    rw [jEq, kEq] at this
    rw [this] at yHeight
    omega

public theorem sum_drop_step {α : Type*} (g : α → ℕ) {S : List α} {k : ℕ} {x : α}
    (at_k : S[k]? = some x) :
    ((S.drop k).map g).sum = g x + ((S.drop (k + 1)).map g).sum := by
  have lt : k < S.length := (List.getElem?_eq_some_iff.mp at_k).1
  rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp at_k).2]
  simp

public theorem sum_take_step {α : Type*} (g : α → ℕ) {S : List α} {k : ℕ} {x : α}
    (at_k : S[k]? = some x) :
    ((S.take (k + 1)).map g).sum = ((S.take k).map g).sum + g x := by
  rw [List.take_add_one, at_k]
  simp

public structure RankRouteNode (A : Type*) where
  height : ℕ
  tree : RankThresholdTree (ℕ × ℕ) height
  entries : List A

@[expose] public def rankRouteKids {A : Type*} (start stop : A → ℕ) :
    RankRouteNode A → List (RankRouteNode A)
  | ⟨_, .leaf _, _⟩ => []
  | ⟨_, .branch interval last children, recs⟩ =>
    (List.finRange (last + 1)).map fun i ↦
      ⟨_, children i, childBlockList recs start stop interval (children i).block⟩

@[expose] public def rankRouteFlat {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) : List (RankRouteNode A) :=
  bfsTree (rankRouteKids start stop) RankRouteNode.height ⟨depth, tree, recs⟩

@[expose] public def rankArcFlatNodes {A : Type*} (start stop : A → ℕ) (fanout depth len : ℕ)
    (recs : List A) : List (RankRouteNode A) :=
  rankRouteFlat start stop (canonicalRankLayout fanout depth 0 len) recs

@[expose] public def RankRouteNode.childCount {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) : ℕ :=
  (rankRouteKids start stop x).length

public theorem rankRouteKids_graded {A : Type*} (start stop : A → ℕ) :
    BfsGraded (rankRouteKids start stop) RankRouteNode.height := by
  rintro ⟨h, tree, recs⟩ y mem
  cases tree with
  | leaf _ => simp [rankRouteKids] at mem
  | branch interval last children =>
    simp only [rankRouteKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    rfl

public theorem rankRouteKids_eq_nil_iff {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) :
    rankRouteKids start stop x = [] ↔ x.height = 0 := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree with
  | leaf _ => simp [rankRouteKids]
  | branch interval last children => simp [rankRouteKids]

public theorem rankRouteKids_entries {A : Type*} (start stop : A → ℕ) {x y : RankRouteNode A}
    (mem : y ∈ rankRouteKids start stop x) :
    y.entries = childBlockList x.entries start stop x.tree.block y.tree.block := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree with
  | leaf _ => simp [rankRouteKids] at mem
  | branch interval last children =>
    simp only [rankRouteKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    rfl

public theorem rankRouteKids_canonical {A : Type*} (start stop : A → ℕ) (fanout h base len : ℕ)
    (recs : List A) :
    rankRouteKids start stop ⟨h + 1, canonicalRankLayout fanout (h + 1) base len, recs⟩ =
      (List.finRange ((len - 1) / fanout ^ h + 1)).map fun i ↦
        ⟨h, canonicalRankLayout fanout h (base + i.val * fanout ^ h)
            (min (fanout ^ h) (len - i.val * fanout ^ h)),
          childBlockList recs start stop (base, base + len)
            (base + i.val * fanout ^ h,
              base + i.val * fanout ^ h + min (fanout ^ h) (len - i.val * fanout ^ h))⟩ := by
  change (List.finRange ((len - 1) / fanout ^ h + 1)).map _ = _
  apply List.map_congr_left
  intro i _
  rw [canonicalRankLayout_block]

public theorem rankRouteFlat_eq_cons {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    rankRouteFlat start stop tree recs =
      ⟨depth, tree, recs⟩ :: (rankRouteFlat start stop tree recs).flatMap (rankRouteKids start stop) :=
  bfsTree_eq_cons (rankRouteKids_graded start stop) _

public theorem rankRouteFlat_head {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    (rankRouteFlat start stop tree recs)[0]? = some ⟨depth, tree, recs⟩ := by
  rw [rankRouteFlat_eq_cons]
  rfl

public theorem rankRouteFlat_children {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) {k : ℕ} {x : RankRouteNode A}
    (at_k : (rankRouteFlat start stop tree recs)[k]? = some x) :
    ((rankRouteFlat start stop tree recs).drop
        (bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) k)).take
      (x.childCount start stop) = rankRouteKids start stop x :=
  bfs_children_slice _ (rankRouteFlat_eq_cons start stop tree recs) at_k

public theorem rankRouteFlat_child {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) {k c : ℕ} {x : RankRouteNode A}
    (at_k : (rankRouteFlat start stop tree recs)[k]? = some x) (small : c < x.childCount start stop) :
    (rankRouteFlat start stop tree recs)[
        bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) k + c]? =
      (rankRouteKids start stop x)[c]? :=
  bfs_child_getElem? _ (rankRouteFlat_eq_cons start stop tree recs) at_k small

public theorem rankRouteFlat_lt_firstChild {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) {k : ℕ} {x : RankRouteNode A}
    (at_k : (rankRouteFlat start stop tree recs)[k]? = some x) (inner : 0 < x.childCount start stop) :
    k < bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) k :=
  bfsTree_lt_firstChild (rankRouteKids_graded start stop) _ at_k
    (List.length_pos_iff.mp inner)

public theorem rankRouteFlat_length {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map (RankRouteNode.childCount start stop)).sum + 1 =
      (rankRouteFlat start stop tree recs).length :=
  bfs_length _ (rankRouteFlat_eq_cons start stop tree recs)

public theorem rankArcFlatNodes_canonical {A : Type*} (start stop : A → ℕ) {fanout depth len : ℕ}
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) (recs : List A) :
    ∀ x ∈ rankArcFlatNodes start stop fanout depth len recs, ∃ base size : ℕ,
      0 < size ∧ size ≤ fanout ^ x.height ∧ x.tree = canonicalRankLayout fanout x.height base size := by
  refine bfsForest_invariant _ (fun x : RankRouteNode A ↦ ∃ base size : ℕ,
      0 < size ∧ size ≤ fanout ^ x.height ∧ x.tree = canonicalRankLayout fanout x.height base size)
    ?_ _ _ ?_
  · rintro ⟨h, tree, es⟩ ⟨base, size, pos, fit, eq⟩ y mem
    dsimp only at eq fit
    subst eq
    cases h with
    | zero => simp [canonicalRankLayout, rankRouteKids] at mem
    | succ h =>
      rw [rankRouteKids_canonical] at mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      have widthPos : 0 < fanout ^ h := pow_pos fanoutPos _
      have before : i.val * fanout ^ h < size := by
        have le := (Nat.le_div_iff_mul_le widthPos).mp (Nat.le_of_lt_succ i.isLt)
        omega
      exact ⟨_, _, lt_min widthPos (by omega), min_le_left _ _, rfl⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨0, len, nonempty, capacity, rfl⟩

@[expose] public noncomputable def RankRouteNode.cache {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (x : RankRouteNode A) :
    RankThresholdTree RankArcCacheNode x.height :=
  buildRankArcCacheList start stop center R lo hi x.tree x.entries

@[expose] public noncomputable def RankRouteNode.value {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (x : RankRouteNode A) : RankArcCacheNode :=
  (x.cache start stop center R lo hi).rootValue

@[expose] public def rankTreeKids {H : Type*} :
    (Σ j, RankThresholdTree H j) → List (Σ j, RankThresholdTree H j)
  | ⟨_, .leaf _⟩ => []
  | ⟨_, .branch _ last children⟩ => (List.finRange (last + 1)).map fun i ↦ ⟨_, children i⟩

public theorem rankTreeKids_graded {H : Type*} :
    BfsGraded (rankTreeKids (H := H)) Sigma.fst := by
  rintro ⟨h, tree⟩ y mem
  cases tree with
  | leaf _ => simp [rankTreeKids] at mem
  | branch _ last children =>
    simp only [rankTreeKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    rfl

public theorem rankTreeKids_cache {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (x : RankRouteNode A) :
    rankTreeKids ⟨x.height, x.cache start stop center R lo hi⟩ =
      (rankRouteKids start stop x).map fun y ↦ ⟨y.height, y.cache start stop center R lo hi⟩ := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree with
  | leaf _ => rfl
  | branch interval last children =>
    simp only [rankRouteKids, List.map_map]
    rfl

public theorem rankRouteFlat_cache {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    bfsTree rankTreeKids Sigma.fst
        (⟨depth, buildRankArcCacheList start stop center R lo hi tree recs⟩ :
          Σ j, RankThresholdTree RankArcCacheNode j) =
      (rankRouteFlat start stop tree recs).map fun x ↦ ⟨x.height, x.cache start stop center R lo hi⟩ :=
  bfsForest_map _ _ (fun x : RankRouteNode A ↦
      (⟨x.height, x.cache start stop center R lo hi⟩ : Σ j, RankThresholdTree RankArcCacheNode j))
    (rankTreeKids_cache start stop center R lo hi) (depth + 1) [⟨depth, tree, recs⟩]

public theorem rankRouteFlat_cache_getElem? {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (k : ℕ) :
    (bfsTree rankTreeKids Sigma.fst
        (⟨depth, buildRankArcCacheList start stop center R lo hi tree recs⟩ :
          Σ j, RankThresholdTree RankArcCacheNode j))[k]? =
      ((rankRouteFlat start stop tree recs)[k]?).map
        fun x ↦ ⟨x.height, x.cache start stop center R lo hi⟩ := by
  rw [rankRouteFlat_cache, List.getElem?_map]

public theorem rankRouteFlat_root_cache {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    (⟨depth, tree, recs⟩ : RankRouteNode A).cache start stop center R lo hi =
      buildRankArcCacheList start stop center R lo hi tree recs :=
  rfl

public theorem RankRouteNode.cache_children {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (x : RankRouteNode A) :
    rankTreeKids ⟨x.height, x.cache start stop center R lo hi⟩ =
      (rankRouteKids start stop x).map fun y ↦ ⟨y.height, y.cache start stop center R lo hi⟩ :=
  rankTreeKids_cache start stop center R lo hi x

public theorem RankRouteNode.value_own {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (x : RankRouteNode A) :
    (x.value start stop center R lo hi).interval = x.tree.block ∧
      (x.value start stop center R lo hi).own =
        ownArcFieldList ((wholeBlockList x.entries start stop x.tree.block).map center) R lo hi := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree <;> exact ⟨rfl, rfl⟩

public theorem RankRouteNode.value_leaf {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (x : RankRouteNode A) (leaf : x.childCount start stop = 0) :
    (x.value start stop center R lo hi).cover = (x.value start stop center R lo hi).own ∧
      (x.value start stop center R lo hi).hit = (x.value start stop center R lo hi).own := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree with
  | leaf _ => exact ⟨rfl, rfl⟩
  | branch interval last children => simp [RankRouteNode.childCount, rankRouteKids] at leaf

public theorem RankRouteNode.value_inner {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (x : RankRouteNode A) (inner : 0 < x.childCount start stop) :
    (x.value start stop center R lo hi).cover =
        mergeArcFieldMin R lo (x.value start stop center R lo hi).own
          (foldArcChildMax R lo ((rankRouteKids start stop x).map fun y ↦
            (y.value start stop center R lo hi).cover)) ∧
      (x.value start stop center R lo hi).hit =
        mergeArcFieldMin R lo (x.value start stop center R lo hi).own
          (foldArcChildMin R lo ((rankRouteKids start stop x).map fun y ↦
            (y.value start stop center R lo hi).hit)) := by
  obtain ⟨h, tree, recs⟩ := x
  cases tree with
  | leaf _ => simp [RankRouteNode.childCount, rankRouteKids] at inner
  | branch interval last children =>
    simp only [rankRouteKids, List.map_map]
    exact ⟨rfl, rfl⟩

private theorem layerSum_branch (weight : RankArcCacheNode → ℕ) {d last : ℕ} (v : RankArcCacheNode)
    (ch : Fin (last + 1) → RankThresholdTree RankArcCacheNode d) :
    ∑ i ∈ Finset.range (d + 1 + 1), rankArcLayerSum weight i (.branch v last ch) =
      weight v + ∑ c, ∑ i ∈ Finset.range (d + 1), rankArcLayerSum weight i (ch c) := by
  rw [Finset.sum_range_succ', add_comm]
  change weight v + ∑ i ∈ Finset.range (d + 1), ∑ c, rankArcLayerSum weight i (ch c) = _
  rw [Finset.sum_comm]

public theorem rankRouteFlat_layerSum {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (weight : RankArcCacheNode → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map fun x ↦ weight (x.value start stop center R lo hi)).sum =
      ∑ i ∈ Finset.range (depth + 1),
        rankArcLayerSum weight i (buildRankArcCacheList start stop center R lo hi tree recs) := by
  have sum := bfsForest_sum (rankRouteKids_graded start stop)
    (fun x : RankRouteNode A ↦ weight (x.value start stop center R lo hi))
    (fun x ↦ ∑ i ∈ Finset.range (x.height + 1),
      rankArcLayerSum weight i (x.cache start stop center R lo hi)) ?_ (depth + 1)
    [⟨depth, tree, recs⟩] (by simp)
  · refine sum.trans ?_
    simp
    rfl
  · rintro ⟨h, t, es⟩
    cases t with
    | leaf _ => simp [rankRouteKids, rankArcLayerSum, RankRouteNode.value]
    | branch interval last children =>
      refine (layerSum_branch weight _ _).trans ?_
      simp only [rankRouteKids, List.map_map, Fin.sum_univ_def]
      rfl

public theorem rankRouteFlat_length_eq_nodeCount {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) :
    (rankRouteFlat start stop tree recs).length =
      rankArcCacheNodeCount (buildRankArcCacheList start stop center R lo hi tree recs) := by
  have := rankRouteFlat_layerSum start stop center R lo hi (fun _ ↦ 1) tree recs
  simpa [rankArcCacheNodeCount] using this

public theorem rankRouteFlat_totalPieces {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) :
    ((rankRouteFlat start stop tree recs).map fun x ↦
        (x.value start stop center R lo hi).pieceCount).sum =
      rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi tree recs) :=
  rankRouteFlat_layerSum start stop center R lo hi _ tree recs

public theorem rankArcFlatNodes_length_le {A : Type*} (start stop : A → ℕ) (recs : List A)
    {len : ℕ} (nonempty : 0 < len) :
    (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).length ≤
      (rankArcDepth len + 1) * len := by
  unfold rankArcFlatNodes
  rw [rankRouteFlat_length_eq_nodeCount start stop (fun _ ↦ (0, 0)) 0 0 1]
  exact buildRankArcCacheList_nodeCount_le start stop _ 0 0 1 recs nonempty

public theorem rankRouteFlat_childCount_sum {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map fun x ↦ x.childCount start stop + 1).sum + 1 =
      2 * (rankRouteFlat start stop tree recs).length := by
  have len := rankRouteFlat_length start stop tree recs
  have split := sum_map_add_eq (rankRouteFlat start stop tree recs) (RankRouteNode.childCount start stop)
    (fun _ ↦ 1) (fun x ↦ x.childCount start stop + 1) (fun _ _ ↦ rfl)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at split
  omega

@[expose] public def rankRouteScan {A : Type*} (start stop : A → ℕ) (weight : ℕ → ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → List A → ℕ
  | _, .leaf _, recs => recs.length * weight 0
  | _, .branch interval last children, recs =>
    recs.length * weight (last + 1) +
      ∑ i, rankRouteScan start stop weight (children i)
        (childBlockList recs start stop interval (children i).block)

public theorem rankRouteFlat_weighted_eq {A : Type*} (start stop : A → ℕ) (weight : ℕ → ℕ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map fun x ↦
        x.entries.length * weight (x.childCount start stop)).sum =
      rankRouteScan start stop weight tree recs := by
  have sum := bfsForest_sum (rankRouteKids_graded start stop)
    (fun x : RankRouteNode A ↦ x.entries.length * weight (x.childCount start stop))
    (fun x ↦ rankRouteScan start stop weight x.tree x.entries) ?_ (depth + 1)
    [⟨depth, tree, recs⟩] (by simp)
  · refine sum.trans ?_
    simp
  · rintro ⟨h, t, es⟩
    cases t with
    | leaf _ => simp [rankRouteScan, RankRouteNode.childCount, rankRouteKids]
    | branch interval last children =>
      simp only [rankRouteScan, RankRouteNode.childCount, rankRouteKids, List.length_map,
        List.length_finRange, List.map_map, Fin.sum_univ_def]
      rfl

private theorem layout_block_pos {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) :
    tree.block.1 < tree.block.2 := by
  induction tree with
  | leaf p =>
    have h : p.2 = p.1 + 1 := layout
    change p.1 < p.2
    omega
  | branch p last children ih =>
    obtain ⟨valid, partition⟩ := layout
    let i : Fin (last + 1) := ⟨0, Nat.zero_lt_succ _⟩
    have inside := (partition (children i).block.1).mpr ⟨i, le_rfl, ih i (valid i)⟩
    exact inside.1.trans_lt inside.2

private theorem layout_child_within {depth last : ℕ} {p : ℕ × ℕ}
    {children : Fin (last + 1) → RankThresholdTree (ℕ × ℕ) depth}
    (layout : (RankThresholdTree.branch p last children).isRankLayout) (i : Fin (last + 1)) :
    p.1 ≤ (children i).block.1 ∧ (children i).block.2 ≤ p.2 := by
  obtain ⟨valid, partition⟩ := layout
  have width := layout_block_pos (children i) (valid i)
  have first := (partition (children i).block.1).mpr ⟨i, le_rfl, width⟩
  have lastRank := (partition ((children i).block.2 - 1)).mpr ⟨i, by omega, by omega⟩
  exact ⟨first.1, by have endIn := lastRank.2; omega⟩

private theorem sum_map_filter_ite {A : Type*} (l : List A) (p : A → Bool) (f : A → ℕ) :
    ((l.filter p).map f).sum = (l.map fun r ↦ if p r = true then f r else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

private theorem finset_sum_list {ι A : Type*} (s : Finset ι) (l : List A) (h : ι → A → ℕ) :
    ∑ i ∈ s, (l.map (h i)).sum = (l.map fun r ↦ ∑ i ∈ s, h i r).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

private theorem list_sum_le {A : Type*} (l : List A) (f g : A → ℕ) (le : ∀ r ∈ l, f r ≤ g r) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le a List.mem_cons_self) (ih fun r m ↦ le r (List.mem_cons_of_mem _ m))

private theorem probe_step {depth last : ℕ} {p : ℕ × ℕ}
    {children : Fin (last + 1) → RankThresholdTree (ℕ × ℕ) depth}
    (layout : (RankThresholdTree.branch p last children).isRankLayout) {lo hi : ℕ} (pos : lo < hi) :
    1 + ∑ i, (if (¬(lo ≤ p.1 ∧ p.2 ≤ hi) ∧ lo < (children i).block.2 ∧ (children i).block.1 < hi)
        then rankRangeProbes id lo hi (children i) else 0) ≤
      rankRangeProbes id lo hi (.branch p last children) := by
  simp only [rankRangeProbes, id_eq]
  split
  · rename_i stopHere
    have zero : ∑ i, (if (¬(lo ≤ p.1 ∧ p.2 ≤ hi) ∧ lo < (children i).block.2 ∧
        (children i).block.1 < hi) then rankRangeProbes id lo hi (children i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have within := layout_child_within layout i
      split
      · omega
      · rfl
    omega
  · exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ by split <;> omega) 1

public theorem rankRouteScan_le_probes {A : Type*} (start stop : A → ℕ) (weight : ℕ → ℕ)
    {fanout B : ℕ} (bounded : ∀ k ≤ fanout, weight k ≤ B) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (branching : tree.disjointFanout fanout) (recs : List A)
    (positive : ∀ r ∈ recs, start r < stop r) :
    rankRouteScan start stop weight tree recs ≤
      B * (recs.map fun r ↦ rankRangeProbes id (start r) (stop r) tree).sum := by
  induction tree generalizing recs with
  | leaf interval =>
    have w0 := bounded 0 (Nat.zero_le _)
    simp only [rankRouteScan, rankRangeProbes, List.map_const', List.sum_replicate, smul_eq_mul,
      mul_one]
    rw [Nat.mul_comm B]
    exact Nat.mul_le_mul_left _ w0
  | branch interval last children ih =>
    have layout' := layout
    obtain ⟨valid, _⟩ := layout'
    obtain ⟨fanoutLe, childFanout, _⟩ := branching
    have wl := bounded (last + 1) fanoutLe
    have childBound (i : Fin (last + 1)) :
        rankRouteScan start stop weight (children i)
            (childBlockList recs start stop interval (children i).block) ≤
          B * (recs.map fun r ↦ if (¬(start r ≤ interval.1 ∧ interval.2 ≤ stop r) ∧
            start r < (children i).block.2 ∧ (children i).block.1 < stop r)
              then rankRangeProbes id (start r) (stop r) (children i) else 0).sum := by
      refine (ih i (valid i) (childFanout i) _ fun r mem ↦ positive r (List.mem_filter.mp mem).1).trans ?_
      rw [sum_map_filter_ite]
      simp only [decide_eq_true_eq]
      exact le_rfl
    calc rankRouteScan start stop weight (.branch interval last children) recs
        = recs.length * weight (last + 1) + ∑ i, rankRouteScan start stop weight (children i)
            (childBlockList recs start stop interval (children i).block) := rfl
      _ ≤ B * recs.length + ∑ i, B * (recs.map fun r ↦ if (¬(start r ≤ interval.1 ∧
            interval.2 ≤ stop r) ∧ start r < (children i).block.2 ∧ (children i).block.1 < stop r)
              then rankRangeProbes id (start r) (stop r) (children i) else 0).sum := by
        refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ childBound i)
        rw [Nat.mul_comm B]
        exact Nat.mul_le_mul_left _ wl
      _ = B * (recs.map fun r ↦ 1 + ∑ i, if (¬(start r ≤ interval.1 ∧
            interval.2 ≤ stop r) ∧ start r < (children i).block.2 ∧ (children i).block.1 < stop r)
              then rankRangeProbes id (start r) (stop r) (children i) else 0).sum := by
        rw [← Finset.mul_sum, finset_sum_list, ← Nat.mul_add,
          ← sum_map_add_eq recs (fun _ ↦ 1) _ _ (fun _ _ ↦ rfl)]
        simp
      _ ≤ B * (recs.map fun r ↦ rankRangeProbes id (start r) (stop r)
            (.branch interval last children)).sum :=
        Nat.mul_le_mul_left _ (list_sum_le _ _ _ fun r mem ↦ probe_step layout (positive r mem))

public theorem rankArcFlat_weighted_le {A : Type*} (start stop : A → ℕ) (weight : ℕ → ℕ)
    {fanout depth len B : ℕ} (fanoutPos : 0 < fanout) (nonempty : 0 < len)
    (capacity : len ≤ fanout ^ depth) (bounded : ∀ k ≤ fanout, weight k ≤ B) (recs : List A)
    (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop fanout depth len recs).map fun x ↦
        x.entries.length * weight (x.childCount start stop)).sum ≤
      B * (recs.length * (1 + 2 * fanout * depth)) := by
  have valid := canonicalRankLayout_valid fanout depth 0 len fanoutPos nonempty capacity
  have branching := canonicalRankLayout_disjointFanout fanout depth 0 len fanoutPos nonempty capacity
  unfold rankArcFlatNodes
  rw [rankRouteFlat_weighted_eq]
  refine (rankRouteScan_le_probes start stop weight bounded _ valid branching recs positive).trans
    (Nat.mul_le_mul_left _ ?_)
  calc (recs.map fun r ↦ rankRangeProbes id (start r) (stop r)
          (canonicalRankLayout fanout depth 0 len)).sum
      ≤ (recs.map fun _ ↦ 1 + 2 * fanout * depth).sum := list_sum_le _ _ _ fun r _ ↦ by
        have bound := (rankRangeProbes_le (lo := start r) (hi := stop r) _ valid branching).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left (fanout * depth)
            (rankBoundaryCount_le_two (start r) (stop r) _)) 1)
        calc _ ≤ 1 + fanout * depth * 2 := bound
          _ = 1 + 2 * fanout * depth := by ring
    _ = recs.length * (1 + 2 * fanout * depth) := by simp

public theorem rankArcFlat_entries_le {A : Type*} (start stop : A → ℕ)
    {fanout depth len : ℕ} (fanoutPos : 0 < fanout) (nonempty : 0 < len)
    (capacity : len ≤ fanout ^ depth) (recs : List A) (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop fanout depth len recs).map fun x ↦ x.entries.length).sum ≤
      recs.length * (1 + 2 * fanout * depth) := by
  have := rankArcFlat_weighted_le start stop (fun _ ↦ 1) (B := 1) fanoutPos nonempty capacity
    (fun _ _ ↦ le_rfl) recs positive
  simpa using this

public theorem rankArcFlat_scan_le {A : Type*} (start stop : A → ℕ)
    {fanout depth len : ℕ} (fanoutPos : 0 < fanout) (nonempty : 0 < len)
    (capacity : len ≤ fanout ^ depth) (recs : List A) (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop fanout depth len recs).map fun x ↦
        x.entries.length * (1 + x.childCount start stop)).sum ≤
      (1 + fanout) * (recs.length * (1 + 2 * fanout * depth)) :=
  rankArcFlat_weighted_le start stop (fun k ↦ 1 + k) fanoutPos nonempty capacity
    (fun _ le ↦ Nat.add_le_add_left le 1) recs positive

@[expose] public def RankRouteNode.ownCount {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) : ℕ :=
  (wholeBlockList x.entries start stop x.tree.block).length

public theorem RankRouteNode.ownCount_le {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) :
    x.ownCount start stop ≤ x.entries.length :=
  List.length_filter_le _ _

public theorem rankArcFlat_ownCount_le {A : Type*} (start stop : A → ℕ)
    {fanout depth len : ℕ} (fanoutPos : 0 < fanout) (nonempty : 0 < len)
    (capacity : len ≤ fanout ^ depth) (recs : List A) (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop fanout depth len recs).map fun x ↦ x.ownCount start stop + 1).sum ≤
      recs.length * (1 + 2 * fanout * depth) +
        (rankArcFlatNodes start stop fanout depth len recs).length := by
  have entries := rankArcFlat_entries_le start stop fanoutPos nonempty capacity recs positive
  have split := sum_map_add_eq (rankArcFlatNodes start stop fanout depth len recs)
    (RankRouteNode.ownCount start stop) (fun _ ↦ 1) (fun x ↦ x.ownCount start stop + 1)
    (fun _ _ ↦ rfl)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at split
  have own := list_sum_le (rankArcFlatNodes start stop fanout depth len recs)
    (RankRouteNode.ownCount start stop) (fun x ↦ x.entries.length)
    (fun x _ ↦ x.ownCount_le start stop)
  omega

@[expose] public noncomputable def rankArcFlatUpCost {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (x : RankRouteNode A) : ℕ :=
  let own := (x.value start stop center R lo hi).own
  let fsC := (rankRouteKids start stop x).map fun y ↦ (y.value start stop center R lo hi).cover
  let fsH := (rankRouteKids start stop x).map fun y ↦ (y.value start stop center R lo hi).hit
  foldPrefixCost (foldArcChildMax R lo) fsC + foldPrefixCost (foldArcChildMin R lo) fsH +
    700 * (2 * arcFieldPieceCount own + arcFieldPieceCount (foldArcChildMax R lo fsC) +
      arcFieldPieceCount (foldArcChildMin R lo fsH)) + 360 * (fsC.length + 1) + 700

public theorem rankRouteFlat_child_fields {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    {k : ℕ} {x : RankRouteNode A} (at_k : (rankRouteFlat start stop tree recs)[k]? = some x)
    (field : RankArcCacheNode → Option (List (ℝ × (ℝ × ℝ)))) :
    (rankRouteKids start stop x).map (fun y ↦ field (y.value start stop center R lo hi)) =
      (((rankRouteFlat start stop tree recs).drop
          (bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) k)).take
        (x.childCount start stop)).map fun y ↦ field (y.value start stop center R lo hi) := by
  rw [rankRouteFlat_children start stop tree recs at_k]

public theorem rankArcFlat_scan_example :
    ((rankArcFlatNodes (fun _ : Unit ↦ 1) (fun _ ↦ 4) 2 2 4 [()]).map fun x ↦
        x.entries.length * (1 + x.childCount (fun _ : Unit ↦ 1) (fun _ ↦ 4))).sum = 10 := by
  decide

#print axioms bfsForest_flatMap
#print axioms bfsForest_succ_eq
#print axioms bfsForest_sum
#print axioms bfsForest_invariant
#print axioms bfsForest_map
#print axioms bfsForest_pairwise
#print axioms bfsTree_eq_cons
#print axioms bfsFirstChild_zero
#print axioms bfsFirstChild_succ
#print axioms bfs_children_slice
#print axioms bfs_child_getElem?
#print axioms bfs_length
#print axioms bfsTree_lt_firstChild
#print axioms sum_drop_step
#print axioms sum_take_step
#print axioms rankRouteKids_graded
#print axioms rankRouteKids_eq_nil_iff
#print axioms rankRouteKids_entries
#print axioms rankRouteKids_canonical
#print axioms rankRouteFlat_eq_cons
#print axioms rankRouteFlat_head
#print axioms rankRouteFlat_children
#print axioms rankRouteFlat_child
#print axioms rankRouteFlat_lt_firstChild
#print axioms rankRouteFlat_length
#print axioms rankArcFlatNodes_canonical
#print axioms rankTreeKids_graded
#print axioms rankTreeKids_cache
#print axioms rankRouteFlat_cache
#print axioms rankRouteFlat_cache_getElem?
#print axioms rankRouteFlat_root_cache
#print axioms RankRouteNode.cache_children
#print axioms RankRouteNode.value_own
#print axioms RankRouteNode.value_leaf
#print axioms RankRouteNode.value_inner
#print axioms rankRouteFlat_layerSum
#print axioms rankRouteFlat_length_eq_nodeCount
#print axioms rankRouteFlat_totalPieces
#print axioms rankArcFlatNodes_length_le
#print axioms rankRouteFlat_childCount_sum
#print axioms rankRouteFlat_weighted_eq
#print axioms rankRouteScan_le_probes
#print axioms rankArcFlat_weighted_le
#print axioms rankArcFlat_entries_le
#print axioms rankArcFlat_scan_le
#print axioms RankRouteNode.ownCount_le
#print axioms rankArcFlat_ownCount_le
#print axioms rankRouteFlat_child_fields
#print axioms rankArcFlat_scan_example

end BaselineAudit
