module

public import RankArcCacheFieldsAudit
public import RankArcRangeLazyAudit
public import ArcChainMinimalAudit
import all RankArcCacheBuildAudit

namespace BaselineAudit

open Set

@[expose] public def wholeBlockList {A : Type*} (recs : List A) (start stop : A → ℕ)
    (block : ℕ × ℕ) : List A :=
  recs.filter fun r ↦ decide (start r ≤ block.1 ∧ block.2 ≤ stop r)

@[expose] public def childBlockList {A : Type*} (recs : List A) (start stop : A → ℕ)
    (parent child : ℕ × ℕ) : List A :=
  recs.filter fun r ↦
    decide (¬(start r ≤ parent.1 ∧ parent.2 ≤ stop r) ∧ start r < child.2 ∧ child.1 < stop r)

public theorem wholeBlockList_mem {A : Type*} {recs : List A} {records : Finset A}
    (same : ∀ r, r ∈ recs ↔ r ∈ records) (start stop : A → ℕ) (block : ℕ × ℕ) :
    ∀ r, r ∈ wholeBlockList recs start stop block ↔ r ∈ wholeBlockRecords records start stop block := by
  intro r
  simp only [wholeBlockList, wholeBlockRecords, List.mem_filter, Finset.mem_filter,
    decide_eq_true_eq, same]

public theorem childBlockList_mem {A : Type*} {recs : List A} {records : Finset A}
    (same : ∀ r, r ∈ recs ↔ r ∈ records) (start stop : A → ℕ) (parent child : ℕ × ℕ) :
    ∀ r, r ∈ childBlockList recs start stop parent child ↔
      r ∈ childBlockRecords records start stop parent child := by
  intro r
  simp only [childBlockList, childBlockRecords, List.mem_filter, Finset.mem_filter,
    decide_eq_true_eq, same]

@[expose] public noncomputable def ownArcFieldList (centers : List (ℝ × ℝ)) (R lo hi : ℝ) :
    Option (List (ℝ × (ℝ × ℝ))) :=
  (paddedLowerEnvelopePlan centers).map (fun t ↦ t.envelope true R lo hi)

public theorem buildOwnArcFieldPadded_eq_list {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    buildOwnArcFieldPadded records center R lo hi = ownArcFieldList (records.toList.map center) R lo hi :=
  rfl

public theorem ownArcFieldList_spec {A : Type*} (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    let field := ownArcFieldList (recs.map center) R lo hi
    let own := fun x ↦ attachedArcThreshold records (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
    arcFieldRepresents R lo hi field own ∧ arcFieldPieceCount field ≤ records.card := by
  by_cases nonempty : records.Nonempty
  · let centers := recs.map center
    have localFull (p : ℝ × ℝ) (member : p ∈ centers) (x : ℝ) (bounds : x ∈ Icc lo hi) :
        0 ≤ R - (x - p.1)^2 := by
      obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
      exact full r ((same r).mp present) x bounds
    have centersNonempty : centers ≠ [] := by
      obtain ⟨r, present⟩ := nonempty
      have member : center r ∈ centers := List.mem_map.mpr ⟨r, (same r).mpr present, rfl⟩
      exact fun h ↦ by simp [h] at member
    obtain ⟨t, built, span, length, _⟩ :=
      paddedLowerEnvelopePlan_envelope true R lo hi centers positive centersNonempty localFull
    have family : (records.toList.map center).toFinset = centers.toFinset := by
      ext p
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_toList, centers, same]
    have eq : ownArcFieldList centers R lo hi = some (t.envelope true R lo hi) := by
      unfold ownArcFieldList
      rw [built]
      rfl
    dsimp only
    rw [eq]
    exact ownArcField_of_commonEnvelope records center R lo hi positive nonempty
      (t.value true R) (t.value_continuous true R) _ (family ▸ span) (family ▸ length)
  · have empty : records = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst records
    have nil : recs = [] := List.eq_nil_iff_forall_not_mem.mpr fun r mem ↦ by
      simpa using (same r).mp mem
    subst recs
    simp [ownArcFieldList, paddedLowerEnvelopePlan, arcFieldRepresents, arcFieldPieceCount,
      attachedArcThreshold]

@[expose] public noncomputable def mergeArcFieldMax (R lo : ℝ) :
    Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ)))
  | some left, some right => some (coalesceArcEnds (mergeLowerEnvelopeLists false R lo left right))
  | _, _ => none

@[expose] public noncomputable def foldArcChildMax (R lo : ℝ) :
    List (Option (List (ℝ × (ℝ × ℝ)))) → Option (List (ℝ × (ℝ × ℝ)))
  | [] => none
  | first :: rest => rest.foldl (mergeArcFieldMax R lo) first

@[expose] public noncomputable def foldArcChildMin (R lo : ℝ)
    (fields : List (Option (List (ℝ × (ℝ × ℝ))))) : Option (List (ℝ × (ℝ × ℝ))) :=
  fields.foldl (mergeArcFieldMin R lo) none

public theorem mergeArcFieldMax_spec (R lo hi : ℝ)
    (left right : Option (List (ℝ × (ℝ × ℝ)))) (f g : ℝ → WithTop ℝ)
    (lv : arcFieldRepresents R lo hi left f) (rv : arcFieldRepresents R lo hi right g) :
    arcFieldRepresents R lo hi (mergeArcFieldMax R lo left right) (fun x ↦ max (f x) (g x)) := by
  cases left with
  | none =>
    intro x
    simp [show f x = ⊤ from lv x]
  | some left =>
    cases right with
    | none =>
      intro x
      simp [show g x = ⊤ from rv x]
    | some right =>
      obtain ⟨a, ca, aspan, af⟩ := lv
      obtain ⟨b, cb, bspan, bg⟩ := rv
      obtain ⟨span, -, -⟩ := coalesceMergeLowerEnvelopeLists_spec false R lo hi a b left right aspan bspan
      refine ⟨fun x ↦ max (a x) (b x), ca.max cb, ?_, ?_⟩
      · simpa [arcHeightCombine] using span
      · intro x
        change max (f x) (g x) = ((max (a x) (b x) : ℝ) : WithTop ℝ)
        rw [af x, bg x, WithTop.coe_max]

private theorem foldl_max_le_iff {ι α : Type*} [LinearOrder α] (V : ι → α) :
    ∀ (l : List ι) (a y : α), l.foldl (fun b i ↦ max b (V i)) a ≤ y ↔ a ≤ y ∧ ∀ i ∈ l, V i ≤ y
  | [], a, y => by simp
  | i :: l, a, y => by
    rw [List.foldl_cons, foldl_max_le_iff V l]
    simp only [max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem le_foldl_min_iff {ι α : Type*} [LinearOrder α] (V : ι → α) :
    ∀ (l : List ι) (a y : α), y ≤ l.foldl (fun b i ↦ min b (V i)) a ↔ y ≤ a ∧ ∀ i ∈ l, y ≤ V i
  | [], a, y => by simp
  | i :: l, a, y => by
    rw [List.foldl_cons, le_foldl_min_iff V l]
    simp only [le_min_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private theorem foldl_mergeArcFieldMax_spec {ι : Type*} (R lo hi : ℝ)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ) :
    ∀ (l : List ι) (acc : Option (List (ℝ × (ℝ × ℝ)))) (A : ℝ → WithTop ℝ),
      arcFieldRepresents R lo hi acc A → (∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i)) →
      arcFieldRepresents R lo hi ((l.map F).foldl (mergeArcFieldMax R lo) acc)
        (fun x ↦ l.foldl (fun b i ↦ max b (V i x)) (A x))
  | [], acc, A, av, _ => av
  | i :: l, acc, A, av, sound => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_mergeArcFieldMax_spec R lo hi F V l _ _
      (mergeArcFieldMax_spec R lo hi acc (F i) A (V i) av (sound i (by simp)))
      (fun j mem ↦ sound j (by simp [mem]))

private theorem foldl_mergeArcFieldMin_spec {ι : Type*} (R lo hi : ℝ)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ) :
    ∀ (l : List ι) (acc : Option (List (ℝ × (ℝ × ℝ)))) (A : ℝ → WithTop ℝ),
      arcFieldRepresents R lo hi acc A → (∀ i ∈ l, arcFieldRepresents R lo hi (F i) (V i)) →
      arcFieldRepresents R lo hi ((l.map F).foldl (mergeArcFieldMin R lo) acc)
        (fun x ↦ l.foldl (fun b i ↦ min b (V i x)) (A x))
  | [], acc, A, av, _ => av
  | i :: l, acc, A, av, sound => by
    simp only [List.map_cons, List.foldl_cons]
    exact foldl_mergeArcFieldMin_spec R lo hi F V l _ _
      (mergeArcFieldMin_spec R lo hi acc (F i) A (V i) av (sound i (by simp))).1
      (fun j mem ↦ sound j (by simp [mem]))

public theorem foldArcChildMax_spec {ι : Type*} (R lo hi : ℝ)
    (l : List ι) (children : Finset ι) (same : ∀ i, i ∈ l ↔ i ∈ children) (nonempty : children.Nonempty)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ)
    (sound : ∀ i ∈ children, arcFieldRepresents R lo hi (F i) (V i)) :
    arcFieldRepresents R lo hi (foldArcChildMax R lo (l.map F))
      (fun x ↦ children.sup' nonempty (fun i ↦ V i x)) := by
  cases l with
  | nil =>
    obtain ⟨i, mem⟩ := nonempty
    exact absurd ((same i).mpr mem) (by simp)
  | cons first rest =>
    have valid := foldl_mergeArcFieldMax_spec R lo hi F V rest (F first) (V first)
      (sound first ((same first).mp (by simp))) (fun j mem ↦ sound j ((same j).mp (by simp [mem])))
    have target : (fun x ↦ rest.foldl (fun b i ↦ max b (V i x)) (V first x)) =
        (fun x ↦ children.sup' nonempty (fun i ↦ V i x)) := by
      funext x
      apply le_antisymm
      · refine (foldl_max_le_iff (fun i ↦ V i x) rest _ _).mpr ⟨?_, fun i mem ↦ ?_⟩
        · exact Finset.le_sup' (fun i ↦ V i x) ((same first).mp (by simp))
        · exact Finset.le_sup' (fun i ↦ V i x) ((same i).mp (by simp [mem]))
      · obtain ⟨headLe, restLe⟩ := (foldl_max_le_iff (fun i ↦ V i x) rest _ _).mp le_rfl
        refine Finset.sup'_le nonempty _ fun i mem ↦ ?_
        rcases List.mem_cons.mp ((same i).mpr mem) with rfl | tail
        · exact headLe
        · exact restLe i tail
    simp only [foldArcChildMax, List.map_cons]
    rw [← target]
    exact valid

public theorem foldArcChildMin_spec {ι : Type*} (R lo hi : ℝ)
    (l : List ι) (children : Finset ι) (same : ∀ i, i ∈ l ↔ i ∈ children) (nonempty : children.Nonempty)
    (F : ι → Option (List (ℝ × (ℝ × ℝ)))) (V : ι → ℝ → WithTop ℝ)
    (sound : ∀ i ∈ children, arcFieldRepresents R lo hi (F i) (V i)) :
    arcFieldRepresents R lo hi (foldArcChildMin R lo (l.map F))
      (fun x ↦ children.inf' nonempty (fun i ↦ V i x)) := by
  have valid := foldl_mergeArcFieldMin_spec R lo hi F V l none (fun _ ↦ ⊤) (fun _ ↦ rfl)
    (fun j mem ↦ sound j ((same j).mp mem))
  have target : (fun x ↦ l.foldl (fun b i ↦ min b (V i x)) (⊤ : WithTop ℝ)) =
      (fun x ↦ children.inf' nonempty (fun i ↦ V i x)) := by
    funext x
    apply le_antisymm
    · obtain ⟨-, allLe⟩ := (le_foldl_min_iff (fun i ↦ V i x) l _ _).mp le_rfl
      refine Finset.le_inf' nonempty _ fun i mem ↦ ?_
      exact allLe i ((same i).mpr mem)
    · refine (le_foldl_min_iff (fun i ↦ V i x) l _ _).mpr ⟨le_top, fun i mem ↦ ?_⟩
      exact Finset.inf'_le (fun i ↦ V i x) ((same i).mp mem)
  unfold foldArcChildMin
  rw [← target]
  exact valid

@[expose] public noncomputable def buildRankArcCacheList {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → List A → RankThresholdTree RankArcCacheNode depth
  | _, .leaf interval, recs =>
    let own := ownArcFieldList ((wholeBlockList recs start stop interval).map center) R lo hi
    .leaf ⟨interval, own, own, own⟩
  | _, .branch interval last children, recs =>
    let own := ownArcFieldList ((wholeBlockList recs start stop interval).map center) R lo hi
    let cached := fun i : Fin (last + 1) ↦ buildRankArcCacheList start stop center R lo hi (children i)
      (childBlockList recs start stop interval (children i).block)
    let childCover := foldArcChildMax R lo
      ((List.finRange (last + 1)).map fun i ↦ (cached i).rootValue.cover)
    let childHit := foldArcChildMin R lo
      ((List.finRange (last + 1)).map fun i ↦ (cached i).rootValue.hit)
    .branch ⟨interval, own, mergeArcFieldMin R lo own childCover, mergeArcFieldMin R lo own childHit⟩
      last cached

public theorem buildRankArcCacheList_root {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    let node := (buildRankArcCacheList start stop center R lo hi tree recs).rootValue
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let ref := fun x ↦ (buildRankQueryCache start stop (fun r ↦ height r x) tree records).rootValue
    (∀ x, node.interval = (ref x).interval) ∧
    arcFieldRepresents R lo hi node.own (fun x ↦ (ref x).own) ∧
    arcFieldRepresents R lo hi node.cover (fun x ↦ (ref x).cover) ∧
    arcFieldRepresents R lo hi node.hit (fun x ↦ (ref x).hit) := by
  induction tree generalizing recs records with
  | leaf interval =>
    have own := (ownArcFieldList_spec (wholeBlockList recs start stop interval)
      (wholeBlockRecords records start stop interval) (wholeBlockList_mem same start stop interval)
      center R lo hi positive (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).1
    exact ⟨fun _ ↦ rfl, own, own, own⟩
  | branch interval last children ih =>
    let childList := fun i ↦ childBlockList recs start stop interval (children i).block
    let childRecords := fun i ↦ childBlockRecords records start stop interval (children i).block
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let node := fun i ↦ (buildRankArcCacheList start stop center R lo hi (children i) (childList i)).rootValue
    let ref := fun i x ↦
      (buildRankQueryCache start stop (fun r ↦ height r x) (children i) (childRecords i)).rootValue
    have validOwn := (ownArcFieldList_spec (wholeBlockList recs start stop interval)
      (wholeBlockRecords records start stop interval) (wholeBlockList_mem same start stop interval)
      center R lo hi positive (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).1
    have validChild (i : Fin (last + 1)) := ih i (childList i) (childRecords i)
      (childBlockList_mem same start stop interval (children i).block)
      (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)
    have finRange : ∀ i : Fin (last + 1), i ∈ List.finRange (last + 1) ↔ i ∈ Finset.univ :=
      fun i ↦ by simp
    have cover := foldArcChildMax_spec R lo hi _ Finset.univ finRange Finset.univ_nonempty
      (fun i ↦ (node i).cover) (fun i x ↦ (ref i x).cover) (fun i _ ↦ (validChild i).2.2.1)
    have hit := foldArcChildMin_spec R lo hi _ Finset.univ finRange Finset.univ_nonempty
      (fun i ↦ (node i).hit) (fun i x ↦ (ref i x).hit) (fun i _ ↦ (validChild i).2.2.2)
    exact ⟨fun _ ↦ rfl, validOwn, (mergeArcFieldMin_spec R lo hi _ _ _ _ validOwn cover).1,
      (mergeArcFieldMin_spec R lo hi _ _ _ _ validOwn hit).1⟩

public theorem buildRankArcCacheList_fieldsValid {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (positive : left < right)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    (feasible : ∀ r ∈ recs, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) :
    RankArcTreeFieldsValid R left right (buildRankArcCacheList start stop center R left right tree recs) := by
  classical
  have root {d} (t : RankThresholdTree (ℕ × ℕ) d) (rs : List A)
      (valid : ∀ r ∈ rs, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) :
      RankArcNodeFieldsValid R left right
        (buildRankArcCacheList start stop center R left right t rs).rootValue := by
    obtain ⟨_, own, cover, hit⟩ := buildRankArcCacheList_root start stop center R left right positive t
      rs rs.toFinset (fun r ↦ List.mem_toFinset.symm) (fun r mem ↦ valid r (List.mem_toFinset.mp mem))
    intro mode
    cases mode with
    | own => exact ⟨_, own⟩
    | cover => exact ⟨_, cover⟩
    | hit => exact ⟨_, hit⟩
  induction tree generalizing recs with
  | leaf interval =>
    simpa [buildRankArcCacheList, RankArcTreeFieldsValid, RankThresholdTree.rootValue] using
      root (.leaf interval) recs feasible
  | branch interval last children ih =>
    have here := root (.branch interval last children) recs feasible
    refine ⟨here, ?_⟩
    intro i
    exact ih i (childBlockList recs start stop interval (children i).block)
      (fun r mem ↦ feasible r (List.mem_filter.mp mem).1)

public theorem evaluateRankArcCache_list_eq_query {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) :
    evaluateRankArcCache R x (buildRankArcCacheList start stop center R lo hi tree recs) =
      buildRankQueryCache start stop (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x) tree records := by
  let height := fun r ↦ lowerCircularArc R (center r).1 (center r).2 x
  have root {d} (t : RankThresholdTree (ℕ × ℕ) d) (ls : List A) (rs : Finset A)
      (same : ∀ r, r ∈ ls ↔ r ∈ rs)
      (guards : ∀ r ∈ rs, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
      (buildRankArcCacheList start stop center R lo hi t ls).rootValue.evaluate R x =
        (buildRankQueryCache start stop height t rs).rootValue := by
    obtain ⟨interval, own, cover, hit⟩ :=
      buildRankArcCacheList_root start stop center R lo hi positive t ls rs same guards
    unfold RankArcCacheNode.evaluate
    have hOwn := evaluateArcField_eq own positive point
    have hCover := evaluateArcField_eq cover positive point
    have hHit := evaluateArcField_eq hit positive point
    rw [interval x, hOwn, hCover, hHit]
  induction tree generalizing recs records with
  | leaf p =>
    exact congrArg RankThresholdTree.leaf (root (.leaf p) recs records same full)
  | branch p last children ih =>
    let arc := buildRankArcCacheList start stop center R lo hi (.branch p last children) recs
    let ref := buildRankQueryCache start stop height (.branch p last children) records
    change RankThresholdTree.branch (arc.rootValue.evaluate R x) last (fun i ↦ evaluateRankArcCache R x
      (buildRankArcCacheList start stop center R lo hi (children i)
        (childBlockList recs start stop p (children i).block))) =
      RankThresholdTree.branch ref.rootValue last (fun i ↦ buildRankQueryCache start stop height
        (children i) (childBlockRecords records start stop p (children i).block))
    rw [root (.branch p last children) recs records same full]
    congr 1
    funext i
    exact ih i _ _ (childBlockList_mem same start stop p (children i).block)
      (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)

public theorem evaluateRankArcCache_list_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) :
    evaluateRankArcCache R x (buildRankArcCacheList start stop center R lo hi tree recs) =
      evaluateRankArcCache R x (buildRankArcCache start stop center R lo hi tree records) := by
  rw [evaluateRankArcCache_list_eq_query start stop center R lo hi positive tree recs records same full
    point, evaluateRankArcCache_eq start stop center R lo hi positive tree records full point]

public theorem evaluateRankArcCache_finRange_eq {M : ℕ} (start stop : Fin M → ℕ)
    (center : Fin M → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (full : ∀ r, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) :
    evaluateRankArcCache R x (buildRankArcCacheList start stop center R lo hi tree (List.finRange M)) =
      evaluateRankArcCache R x (buildRankArcCache start stop center R lo hi tree Finset.univ) :=
  evaluateRankArcCache_list_eq start stop center R lo hi positive tree _ _ (fun r ↦ by simp)
    (fun r _ ↦ full r) point

public theorem rankArcListCacheProbes_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (lo hi : ℕ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    rankRangeProbes RankArcCacheNode.interval lo hi
        (buildRankArcCacheList start stop center R left right tree recs) =
      rankRangeProbes id lo hi tree := by
  induction tree generalizing recs with
  | leaf _ => rfl
  | branch interval last children ih =>
    simp only [buildRankArcCacheList, rankRangeProbes, id_eq]
    split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact ih i (childBlockList recs start stop interval (children i).block)

public theorem rankArcListCacheProbes_eq_canonical {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (lo hi : ℕ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A) :
    rankRangeProbes RankArcCacheNode.interval lo hi
        (buildRankArcCacheList start stop center R left right tree recs) =
      rankRangeProbes RankArcCacheNode.interval lo hi
        (buildRankArcCache start stop center R left right tree records) := by
  rw [rankArcListCacheProbes_eq, rankArcCacheProbes_eq]

@[expose] public def RankArcNodeFieldsChain (node : RankArcCacheNode) : Prop :=
  ∀ mode : RankArcFieldMode, ∀ pieces, mode.field node = some pieces →
    pieces.IsChain (fun a b ↦ a.2 ≠ b.2)

@[expose] public def RankArcTreeFieldsChain :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf node => RankArcNodeFieldsChain node
  | _, .branch node _ children => RankArcNodeFieldsChain node ∧ ∀ i, RankArcTreeFieldsChain (children i)

public theorem RankArcTreeFieldsChain.root {depth : ℕ} {t : RankThresholdTree RankArcCacheNode depth}
    (chain : RankArcTreeFieldsChain t) : RankArcNodeFieldsChain t.rootValue := by
  cases t with
  | leaf node => exact chain
  | branch node last children => exact chain.1

private theorem mergeArcFieldMin_isChain (R lo : ℝ) (left right : Option (List (ℝ × (ℝ × ℝ))))
    (lc : ∀ pieces, left = some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2))
    (rc : ∀ pieces, right = some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    ∀ pieces, mergeArcFieldMin R lo left right = some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  intro pieces eq
  cases left with
  | none => exact rc pieces eq
  | some l =>
    cases right with
    | none => exact lc pieces eq
    | some r =>
      cases eq
      exact coalesceArcEnds_isChain _

private theorem mergeArcFieldMax_isChain (R lo : ℝ) (left right : Option (List (ℝ × (ℝ × ℝ)))) :
    ∀ pieces, mergeArcFieldMax R lo left right = some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  intro pieces eq
  cases left with
  | none => cases eq
  | some l =>
    cases right with
    | none => cases eq
    | some r =>
      cases eq
      exact coalesceArcEnds_isChain _

private theorem foldl_mergeArcField_isChain (merge : Option (List (ℝ × (ℝ × ℝ))) →
      Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))))
    (step : ∀ a b, (∀ p, a = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      (∀ p, b = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      ∀ p, merge a b = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    ∀ (fs : List (Option (List (ℝ × (ℝ × ℝ))))) acc,
      (∀ p, acc = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      (∀ f ∈ fs, ∀ p, f = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      ∀ p, fs.foldl merge acc = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)
  | [], _, ac, _ => ac
  | f :: fs, acc, ac, fc => by
    rw [List.foldl_cons]
    exact foldl_mergeArcField_isChain merge step fs _ (step acc f ac (fc f (by simp)))
      (fun g mem ↦ fc g (by simp [mem]))

public theorem foldArcChildMax_isChain (R lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ)))))
    (chains : ∀ f ∈ fs, ∀ p, f = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    ∀ p, foldArcChildMax R lo fs = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  cases fs with
  | nil => intro p eq; cases eq
  | cons first rest =>
    exact foldl_mergeArcField_isChain _ (fun a b _ _ ↦ mergeArcFieldMax_isChain R lo a b) rest first
      (chains first (by simp)) (fun f mem ↦ chains f (by simp [mem]))

public theorem foldArcChildMin_isChain (R lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ)))))
    (chains : ∀ f ∈ fs, ∀ p, f = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    ∀ p, foldArcChildMin R lo fs = some p → p.IsChain (fun a b ↦ a.2 ≠ b.2) :=
  foldl_mergeArcField_isChain _ (mergeArcFieldMin_isChain R lo) fs none (fun _ eq ↦ by cases eq) chains

public theorem buildRankArcCacheList_fieldsChain {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    RankArcTreeFieldsChain (buildRankArcCacheList start stop center R lo hi tree recs) := by
  induction tree generalizing recs with
  | leaf interval =>
    have own := paddedLowerEnvelopePlan_isChain true R lo hi
      ((wholeBlockList recs start stop interval).map center)
    intro mode
    cases mode <;> exact own
  | branch interval last children ih =>
    let cached := fun i : Fin (last + 1) ↦ buildRankArcCacheList start stop center R lo hi (children i)
      (childBlockList recs start stop interval (children i).block)
    have childRoot (i : Fin (last + 1)) : RankArcNodeFieldsChain (cached i).rootValue :=
      (ih i (childBlockList recs start stop interval (children i).block)).root
    have own := paddedLowerEnvelopePlan_isChain true R lo hi
      ((wholeBlockList recs start stop interval).map center)
    have cover := foldArcChildMax_isChain R lo
      ((List.finRange (last + 1)).map fun i ↦ (cached i).rootValue.cover) (by
        intro f mem
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp mem
        exact childRoot i .cover)
    have hit := foldArcChildMin_isChain R lo
      ((List.finRange (last + 1)).map fun i ↦ (cached i).rootValue.hit) (by
        intro f mem
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp mem
        exact childRoot i .hit)
    refine ⟨?_, fun i ↦ ih i _⟩
    intro mode
    cases mode with
    | own => exact own
    | cover => exact mergeArcFieldMin_isChain R lo _ _ own cover
    | hit => exact mergeArcFieldMin_isChain R lo _ _ own hit

public theorem buildRankArcCacheList_root_dominated {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    ∀ mode : RankArcFieldMode,
      arcFieldPieceCount (mode.field (buildRankArcCacheList start stop center R lo hi tree recs).rootValue) ≤
        arcFieldPieceCount (mode.field (buildRankArcCache start stop center R lo hi tree records).rootValue) := by
  obtain ⟨-, lOwn, lCover, lHit⟩ :=
    buildRankArcCacheList_root start stop center R lo hi positive tree recs records same full
  obtain ⟨-, cOwn, cCover, cHit⟩ :=
    buildRankArcCache_root start stop center R lo hi positive tree records full
  have chain := (buildRankArcCacheList_fieldsChain start stop center R lo hi tree recs).root
  intro mode
  cases mode with
  | own => exact arcFieldPieceCount_le_of_same_target lOwn cOwn (chain .own)
  | cover => exact arcFieldPieceCount_le_of_same_target lCover cCover (chain .cover)
  | hit => exact arcFieldPieceCount_le_of_same_target lHit cHit (chain .hit)

#print axioms wholeBlockList_mem
#print axioms childBlockList_mem
#print axioms buildOwnArcFieldPadded_eq_list
#print axioms ownArcFieldList_spec
#print axioms mergeArcFieldMax_spec
#print axioms foldArcChildMax_spec
#print axioms foldArcChildMin_spec
#print axioms buildRankArcCacheList_root
#print axioms buildRankArcCacheList_fieldsValid
#print axioms evaluateRankArcCache_list_eq_query
#print axioms evaluateRankArcCache_list_eq
#print axioms evaluateRankArcCache_finRange_eq
#print axioms rankArcListCacheProbes_eq
#print axioms rankArcListCacheProbes_eq_canonical
#print axioms RankArcTreeFieldsChain.root
#print axioms foldArcChildMax_isChain
#print axioms foldArcChildMin_isChain
#print axioms buildRankArcCacheList_fieldsChain
#print axioms buildRankArcCacheList_root_dominated

end BaselineAudit
