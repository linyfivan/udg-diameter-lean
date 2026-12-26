module

public import RankArcListCacheAudit
public import PaddedEnvelopeBridgeAudit
public import CommonLowerEnvelopeMergeAudit
public import BeyondImp033NPCriterionAudit

set_option autoImplicit false

namespace UDG.Ram.BaseNPEnvelope

open Set BaselineAudit UDG.Ram

@[expose] public def Cuts (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ) : Set ℝ :=
  E ∪ {x | ∃ p ∈ S, ∃ q ∈ S, ∃ y, lowerCircularArcCrossing R p.1 p.2 q.1 q.2 = some (x, y)}

@[expose] public def GoodPieces (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ)
    (pieces : List (ℝ × (ℝ × ℝ))) : Prop :=
  ∀ p ∈ pieces, p.2 ∈ S ∧ p.1 ∈ Cuts S E R

@[expose] public def GoodField (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) : Prop :=
  ∀ pieces, field = some pieces → GoodPieces S E R pieces

@[expose] public def GoodNode (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ) (node : RankArcCacheNode) : Prop :=
  GoodField S E R node.own ∧ GoodField S E R node.cover ∧ GoodField S E R node.hit

@[expose] public def GoodCache (S : Set (ℝ × ℝ)) (E : Set ℝ) (R : ℝ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf node => GoodNode S E R node
  | _, .branch node _ children => GoodNode S E R node ∧ ∀ i, GoodCache S E R (children i)

variable {S : Set (ℝ × ℝ)} {E : Set ℝ} {R : ℝ}

public theorem mem_cuts_of_mem {x : ℝ} (h : x ∈ E) : x ∈ Cuts S E R := Or.inl h

public theorem mem_cuts_of_crossing {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) {x y : ℝ}
    (h : lowerCircularArcCrossing R p.1 p.2 q.1 q.2 = some (x, y)) : x ∈ Cuts S E R :=
  Or.inr ⟨p, hp, q, hq, y, h⟩

public theorem goodPieces_nil : GoodPieces S E R [] := fun _ mem ↦ absurd mem List.not_mem_nil

public theorem GoodPieces.of_subset {ps qs : List (ℝ × (ℝ × ℝ))} (good : GoodPieces S E R qs)
    (sub : ∀ p ∈ ps, p ∈ qs) : GoodPieces S E R ps :=
  fun p mem ↦ good p (sub p mem)

public theorem goodField_none : GoodField S E R none := fun _ h ↦ by cases h

public theorem GoodCache.root {depth : ℕ} {t : RankThresholdTree RankArcCacheNode depth}
    (good : GoodCache S E R t) : GoodNode S E R t.rootValue := by
  cases t with
  | leaf node => exact good
  | branch node last children => exact good.1

public theorem alignArcEnds_preserves {A B : Type*} (P : ℝ → Prop) (QA : A → Prop) (QB : B → Prop)
    (fuel : ℕ) (left : List (ℝ × A)) (right : List (ℝ × B))
    (hl : ∀ l ∈ left, P l.1 ∧ QA l.2) (hr : ∀ r ∈ right, P r.1 ∧ QB r.2) :
    ∀ p ∈ alignArcEnds fuel left right, P p.1 ∧ QA p.2.1 ∧ QB p.2.2 := by
  induction fuel generalizing left right with
  | zero => intro p mem; simp [alignArcEnds] at mem
  | succ fuel ih =>
    cases left with
    | nil => intro p mem; simp [alignArcEnds] at mem
    | cons a ls =>
      cases right with
      | nil => intro p mem; simp [alignArcEnds] at mem
      | cons b rs =>
        have ha := hl a List.mem_cons_self
        have hb := hr b List.mem_cons_self
        have hls : ∀ l ∈ ls, P l.1 ∧ QA l.2 := fun _ m ↦ hl _ (List.mem_cons_of_mem _ m)
        have hrs : ∀ r ∈ rs, P r.1 ∧ QB r.2 := fun _ m ↦ hr _ (List.mem_cons_of_mem _ m)
        intro p mem
        simp only [alignArcEnds, List.mem_cons] at mem
        rcases mem with eq | tail
        · subst p
          refine ⟨?_, ha.2, hb.2⟩
          rcases min_choice a.1 b.1 with h | h
          · change P (min a.1 b.1); rw [h]; exact ha.1
          · change P (min a.1 b.1); rw [h]; exact hb.1
        · split at tail
          · exact ih ls (b :: rs) hls hr p tail
          · split at tail
            · exact ih (a :: ls) rs hl hrs p tail
            · exact ih ls rs hls hrs p tail

public theorem alignArcEnds_endpoint {A B : Type*} (fuel : ℕ)
    (left : List (ℝ × A)) (right : List (ℝ × B)) :
    ∀ p ∈ alignArcEnds fuel left right, p.1 ∈ left.map Prod.fst ∨ p.1 ∈ right.map Prod.fst :=
  fun p mem ↦ (alignArcEnds_preserves (fun x ↦ x ∈ left.map Prod.fst ∨ x ∈ right.map Prod.fst)
    (fun _ ↦ True) (fun _ ↦ True) fuel left right
    (fun _ m ↦ ⟨Or.inl (List.mem_map_of_mem m), trivial⟩)
    (fun _ m ↦ ⟨Or.inr (List.mem_map_of_mem m), trivial⟩) p mem).1

public theorem lowerArcPairEnvelope_hi (wantMin : Bool) (R a b c e lo hi : ℝ) :
    ∀ piece ∈ lowerArcPairEnvelope wantMin R a b c e lo hi,
      piece.hi = hi ∨ ∃ y, lowerCircularArcCrossing R a b c e = some (piece.hi, y) := by
  intro piece mem
  unfold lowerArcPairEnvelope at mem
  cases cross : lowerCircularArcCrossing R a b c e with
  | none =>
    simp only [cross, List.mem_singleton] at mem
    subst mem
    exact Or.inl rfl
  | some location =>
    obtain ⟨x, y⟩ := location
    simp only [cross] at mem
    by_cases inside : lo < x ∧ x < hi
    · rw [ite_eq_left inside] at mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | h
      · exact Or.inr ⟨y, rfl⟩
      · exact Or.inl rfl
      · exact absurd h List.not_mem_nil
    · rw [ite_eq_right inside] at mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact Or.inl rfl

private theorem mergeOrderedLowerArcSpan_good (wantMin : Bool) (lo hi : ℝ) (a b : ℝ × ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hhi : hi ∈ Cuts S E R) :
    GoodPieces S E R (mergeOrderedLowerArcSpan wantMin R lo hi a b) := by
  intro p mem
  unfold mergeOrderedLowerArcSpan at mem
  obtain ⟨piece, pm, rfl⟩ := List.mem_map.mp mem
  refine ⟨?_, ?_⟩
  · change (if piece.useLeft then a else b) ∈ S
    split
    · exact ha
    · exact hb
  · change piece.hi ∈ Cuts S E R
    rcases lowerArcPairEnvelope_hi wantMin R a.1 a.2 b.1 b.2 lo hi piece pm with h | ⟨y, h⟩
    · rw [h]; exact hhi
    · exact mem_cuts_of_crossing ha hb h

public theorem mergeLowerArcSpan_good (wantMin : Bool) (lo hi : ℝ) (a b : ℝ × ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hhi : hi ∈ Cuts S E R) :
    GoodPieces S E R (mergeLowerArcSpan wantMin R lo hi a b) := by
  unfold mergeLowerArcSpan
  split
  · exact mergeOrderedLowerArcSpan_good wantMin lo hi a b ha hb hhi
  · exact mergeOrderedLowerArcSpan_good wantMin lo hi b a hb ha hhi

public theorem resolveAlignedLowerArcs_good (wantMin : Bool) :
    ∀ (lo : ℝ) (aligned : List (ℝ × ((ℝ × ℝ) × (ℝ × ℝ)))),
      (∀ q ∈ aligned, q.1 ∈ Cuts S E R ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S) →
      GoodPieces S E R (resolveAlignedLowerArcs wantMin R lo aligned)
  | _, [], _ => by intro p mem; simp [resolveAlignedLowerArcs] at mem
  | lo, q :: rest, good => by
    intro p mem
    simp only [resolveAlignedLowerArcs, List.mem_append] at mem
    have hq := good q List.mem_cons_self
    rcases mem with first | later
    · exact mergeLowerArcSpan_good wantMin lo q.1 q.2.1 q.2.2 hq.2.1 hq.2.2 hq.1 p first
    · exact resolveAlignedLowerArcs_good wantMin q.1 rest
        (fun r m ↦ good r (List.mem_cons_of_mem _ m)) p later

public theorem mergeLowerEnvelopeLists_good (wantMin : Bool) (lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ)))
    (hl : GoodPieces S E R left) (hr : GoodPieces S E R right) :
    GoodPieces S E R (mergeLowerEnvelopeLists wantMin R lo left right) := by
  have aligned := alignArcEnds_preserves (fun x ↦ x ∈ Cuts S E R) (· ∈ S) (· ∈ S)
    (left.length + right.length) left right
    (fun l m ↦ ⟨(hl l m).2, (hl l m).1⟩) (fun r m ↦ ⟨(hr r m).2, (hr r m).1⟩)
  have ends := resolveAlignedLowerArcs_good (S := S) (E := E) (R := R) wantMin lo _ aligned
  intro p mem
  refine ⟨?_, (ends p mem).2⟩
  rcases mergeLowerEnvelopeLists_support wantMin R lo left right p mem with h | h
  · obtain ⟨l, lm, eq⟩ := List.mem_map.mp h
    rw [← eq]
    exact (hl l lm).1
  · obtain ⟨r, rm, eq⟩ := List.mem_map.mp h
    rw [← eq]
    exact (hr r rm).1

private theorem coalesceArcEndsFrom_sublist' {A : Type*} [DecidableEq A]
    (pending : ℝ × A) (tail : List (ℝ × A)) :
    (coalesceArcEndsFrom pending tail).Sublist (pending :: tail) := by
  induction tail generalizing pending with
  | nil => exact List.Sublist.refl _
  | cons next rest ih =>
    simp only [coalesceArcEndsFrom]
    split
    · exact List.Sublist.cons _ (ih next)
    · exact List.Sublist.cons_cons _ (ih next)

public theorem coalesceArcEnds_sublist {A : Type*} [DecidableEq A] (pieces : List (ℝ × A)) :
    (coalesceArcEnds pieces).Sublist pieces := by
  cases pieces with
  | nil => exact List.Sublist.refl _
  | cons first rest => exact coalesceArcEndsFrom_sublist' first rest

public theorem coalesceArcEnds_good [DecidableEq (ℝ × ℝ)] {pieces : List (ℝ × (ℝ × ℝ))}
    (good : GoodPieces S E R pieces) : GoodPieces S E R (coalesceArcEnds pieces) :=
  good.of_subset fun _ mem ↦ (coalesceArcEnds_sublist pieces).subset mem

public theorem mergeArcFieldMin_good (lo : ℝ) (left right : Option (List (ℝ × (ℝ × ℝ))))
    (hl : GoodField S E R left) (hr : GoodField S E R right) :
    GoodField S E R (mergeArcFieldMin R lo left right) := by
  intro ps h
  cases left with
  | none => exact hr ps (by simpa [mergeArcFieldMin] using h)
  | some l =>
    cases right with
    | none => exact hl ps (by simpa [mergeArcFieldMin] using h)
    | some r =>
      simp only [mergeArcFieldMin, Option.some.injEq] at h
      subst h
      exact coalesceArcEnds_good (mergeLowerEnvelopeLists_good true lo l r (hl l rfl) (hr r rfl))

public theorem mergeArcFieldMax_good (lo : ℝ) (left right : Option (List (ℝ × (ℝ × ℝ))))
    (hl : GoodField S E R left) (hr : GoodField S E R right) :
    GoodField S E R (mergeArcFieldMax R lo left right) := by
  intro ps h
  cases left with
  | none => simp [mergeArcFieldMax] at h
  | some l =>
    cases right with
    | none => simp [mergeArcFieldMax] at h
    | some r =>
      simp only [mergeArcFieldMax, Option.some.injEq] at h
      subst h
      exact coalesceArcEnds_good (mergeLowerEnvelopeLists_good false lo l r (hl l rfl) (hr r rfl))

private theorem foldl_good
    (merge : Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))))
    (step : ∀ a b, GoodField S E R a → GoodField S E R b → GoodField S E R (merge a b)) :
    ∀ (fs : List (Option (List (ℝ × (ℝ × ℝ))))) (acc : Option (List (ℝ × (ℝ × ℝ)))),
      GoodField S E R acc → (∀ f ∈ fs, GoodField S E R f) → GoodField S E R (fs.foldl merge acc)
  | [], _, ha, _ => ha
  | f :: fs, acc, ha, hf => by
    rw [List.foldl_cons]
    exact foldl_good merge step fs _ (step acc f ha (hf f List.mem_cons_self))
      (fun g m ↦ hf g (List.mem_cons_of_mem _ m))

public theorem foldArcChildMax_good (lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ)))))
    (good : ∀ f ∈ fs, GoodField S E R f) : GoodField S E R (foldArcChildMax R lo fs) := by
  cases fs with
  | nil => exact goodField_none
  | cons first rest =>
    exact foldl_good _ (mergeArcFieldMax_good lo) rest first (good first List.mem_cons_self)
      (fun f m ↦ good f (List.mem_cons_of_mem _ m))

public theorem foldArcChildMin_good (lo : ℝ) (fs : List (Option (List (ℝ × (ℝ × ℝ)))))
    (good : ∀ f ∈ fs, GoodField S E R f) : GoodField S E R (foldArcChildMin R lo fs) :=
  foldl_good _ (mergeArcFieldMin_good lo) fs none goodField_none good

public theorem LowerEnvelopeMergeTree.envelope_good (wantMin : Bool) (lo hi : ℝ)
    (t : LowerEnvelopeMergeTree) (family : ∀ p ∈ t.family, p ∈ S) (hhi : hi ∈ E) :
    GoodPieces S E R (t.envelope wantMin R lo hi) := by
  induction t with
  | leaf p =>
    intro q mem
    simp only [LowerEnvelopeMergeTree.envelope, List.mem_singleton] at mem
    subst mem
    exact ⟨family p (by simp [LowerEnvelopeMergeTree.family]), mem_cuts_of_mem hhi⟩
  | join l r ihl ihr =>
    have gl := ihl fun p m ↦ family p (Finset.mem_union_left _ m)
    have gr := ihr fun p m ↦ family p (Finset.mem_union_right _ m)
    exact coalesceArcEnds_good (mergeLowerEnvelopeLists_good wantMin lo _ _ gl gr)

public theorem ownArcFieldList_good (centers : List (ℝ × ℝ)) (lo hi : ℝ)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GoodField S E R (ownArcFieldList centers R lo hi) := by
  intro ps h
  cases centers with
  | nil => simp [ownArcFieldList, paddedLowerEnvelopePlan] at h
  | cons c cs =>
    obtain ⟨t, built, family, -, -⟩ := paddedLowerEnvelopeTree_family (c :: cs) (List.cons_ne_nil _ _)
    have eq : ownArcFieldList (c :: cs) R lo hi = some (t.envelope true R lo hi) := by
      unfold ownArcFieldList
      rw [paddedLowerEnvelopePlan_of_ne_nil (List.cons_ne_nil _ _), built]
      rfl
    rw [eq, Option.some.injEq] at h
    subst h
    refine LowerEnvelopeMergeTree.envelope_good true lo hi t (fun p m ↦ hc p ?_) hhi
    rw [family] at m
    exact List.mem_toFinset.mp m

public theorem buildRankArcCacheList_good {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A)
    (hc : ∀ r ∈ recs, center r ∈ S) (hhi : hi ∈ E) :
    GoodCache S E R (buildRankArcCacheList start stop center R lo hi tree recs) := by
  induction tree generalizing recs with
  | leaf interval =>
    have own := ownArcFieldList_good (S := S) (E := E) (R := R)
      ((wholeBlockList recs start stop interval).map center) lo hi (by
        intro p m
        obtain ⟨r, rm, rfl⟩ := List.mem_map.mp m
        exact hc r (List.mem_filter.mp rm).1) hhi
    exact ⟨own, own, own⟩
  | branch interval last children ih =>
    have own := ownArcFieldList_good (S := S) (E := E) (R := R)
      ((wholeBlockList recs start stop interval).map center) lo hi (by
        intro p m
        obtain ⟨r, rm, rfl⟩ := List.mem_map.mp m
        exact hc r (List.mem_filter.mp rm).1) hhi
    have child (i : Fin (last + 1)) := ih i (childBlockList recs start stop interval (children i).block)
      (fun r m ↦ hc r (List.mem_filter.mp m).1)
    refine ⟨⟨own, ?_, ?_⟩, child⟩
    · refine mergeArcFieldMin_good lo _ _ own (foldArcChildMax_good lo _ ?_)
      intro f m
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp m
      exact (child i).root.2.1
    · refine mergeArcFieldMin_good lo _ _ own (foldArcChildMin_good lo _ ?_)
      intro f m
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp m
      exact (child i).root.2.2

section Depth

variable {L : Set ℝ}

private theorem up {d e : ℕ} {x : ℝ} (hx : x ∈ Adm L d) (h : d ≤ e) : x ∈ Adm L e :=
  Adm.mono L h hx

private theorem sq_mem {d : ℕ} {x : ℝ} (hx : x ∈ Adm L d) : x ^ 2 ∈ Adm L (d + 1) := by
  rw [pow_two]
  exact Adm.mul_mem hx hx

public theorem lowerCircularArcCrossing_adm {d : ℕ} {R a b c e x y : ℝ}
    (hR : R ∈ Adm L d) (ha : a ∈ Adm L d) (hb : b ∈ Adm L d) (hc : c ∈ Adm L d)
    (he : e ∈ Adm L d) (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d)
    (h : lowerCircularArcCrossing R a b c e = some (x, y)) :
    x ∈ Adm L (d + 9) ∧ y ∈ Adm L (d + 9) := by
  simp only [lowerCircularArcCrossing] at h
  split_ifs at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hd : c - a ∈ Adm L (d + 1) := Adm.sub_mem hc ha
  have hk : e - b ∈ Adm L (d + 1) := Adm.sub_mem he hb
  have hq : (c - a) ^ 2 + (e - b) ^ 2 ∈ Adm L (d + 3) := Adm.add_mem (sq_mem hd) (sq_mem hk)
  have hq4 : ((c - a) ^ 2 + (e - b) ^ 2) / 4 ∈ Adm L (d + 4) := Adm.div_mem hq (up four (by omega))
  have hrad : R - ((c - a) ^ 2 + (e - b) ^ 2) / 4 ∈ Adm L (d + 5) :=
    Adm.sub_mem (up hR (by omega)) hq4
  have hdiv : (R - ((c - a) ^ 2 + (e - b) ^ 2) / 4) / ((c - a) ^ 2 + (e - b) ^ 2) ∈ Adm L (d + 6) :=
    Adm.div_mem hrad (up hq (by omega))
  have ht := Adm.sqrt_mem hdiv
  have hmx : (a + c) / 2 ∈ Adm L (d + 2) := Adm.div_mem (Adm.add_mem ha hc) (up two (by omega))
  have hmy : (b + e) / 2 ∈ Adm L (d + 2) := Adm.div_mem (Adm.add_mem hb he) (up two (by omega))
  exact ⟨Adm.add_mem (up hmx (by omega)) (Adm.mul_mem (up hk (by omega)) ht),
    Adm.sub_mem (up hmy (by omega)) (Adm.mul_mem (up hd (by omega)) ht)⟩

public theorem cuts_subset_adm {d e : ℕ}
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) :
    Cuts S E R ⊆ Adm L (max e (d + 9)) := by
  rintro x (hx | ⟨p, hp, q, hq, y, h⟩)
  · exact up (hE hx) (le_max_left _ _)
  · exact up (lowerCircularArcCrossing_adm hR (hS p hp).1 (hS p hp).2 (hS q hq).1 (hS q hq).2
      two four h).1 (le_max_right _ _)

public theorem GoodPieces.adm {d e : ℕ} {pieces : List (ℝ × (ℝ × ℝ))} (good : GoodPieces S E R pieces)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) :
    ∀ p ∈ pieces, p.1 ∈ Adm L (max e (d + 9)) ∧ p.2.1 ∈ Adm L d ∧ p.2.2 ∈ Adm L d :=
  fun p mem ↦ ⟨cuts_subset_adm hS hR hE two four (good p mem).2, hS _ (good p mem).1⟩

public theorem midpoint_adm {m : ℕ} {lo hi : ℝ} (hlo : lo ∈ Adm L m) (hhi : hi ∈ Adm L m)
    (two : (2 : ℝ) ∈ Adm L m) : (lo + hi) / 2 ∈ Adm L (m + 2) :=
  Adm.div_mem (Adm.add_mem hlo hhi) (up two (by omega))

public theorem lowerCircularArc_adm {m : ℕ} {R a b x : ℝ} (hR : R ∈ Adm L m) (ha : a ∈ Adm L m)
    (hb : b ∈ Adm L m) (hx : x ∈ Adm L m) : lowerCircularArc R a b x ∈ Adm L (m + 5) := by
  unfold lowerCircularArc
  have h1 : (x - a) ^ 2 ∈ Adm L (m + 2) := sq_mem (Adm.sub_mem hx ha)
  have h2 : R - (x - a) ^ 2 ∈ Adm L (m + 3) := Adm.sub_mem (up hR (by omega)) h1
  exact Adm.sub_mem (up hb (by omega)) (Adm.sqrt_mem h2)

public theorem pairSampleHeight_adm {d e : ℕ}
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d)
    {lo hi : ℝ} (hlo : lo ∈ Cuts S E R) (hhi : hi ∈ Cuts S E R) {p : ℝ × ℝ} (hp : p ∈ S) :
    (lo + hi) / 2 ∈ Adm L (max e (d + 9) + 2) ∧
      lowerCircularArc R p.1 p.2 ((lo + hi) / 2) ∈ Adm L (max e (d + 9) + 7) := by
  have m := cuts_subset_adm hS hR hE two four
  have dm : d ≤ max e (d + 9) + 2 := by omega
  have mid := midpoint_adm (m hlo) (m hhi) (up two (by omega))
  refine ⟨mid, ?_⟩
  exact lowerCircularArc_adm (up hR dm) (up (hS p hp).1 dm) (up (hS p hp).2 dm) mid

end Depth

public theorem redundantSubdivision_valid_not_good (z : ℝ) (pos : 0 < z) (lt : z < 1) :
    let pieces : List (ℝ × (ℝ × ℝ)) := [(z, (0, 0)), (1, (0, 0))]
    arcEndListValid (representsLowerHeight 1 (lowerCircularArc 1 0 0)) 0 1 pieces ∧
      ¬ GoodPieces {((0 : ℝ), (0 : ℝ))} {0, 1} 1 pieces := by
  intro pieces
  have rad : ∀ x ∈ Icc (0 : ℝ) 1, representsLowerHeight 1 (lowerCircularArc 1 0 0) (0, 0) x := by
    intro x hx
    refine ⟨?_, rfl⟩
    nlinarith [hx.1, hx.2]
  refine ⟨⟨pos, lt.le, fun x hx ↦ rad x ⟨hx.1, hx.2.trans lt.le⟩, lt, le_rfl,
    fun x hx ↦ rad x ⟨pos.le.trans hx.1, hx.2⟩, rfl⟩, ?_⟩
  intro good
  obtain ⟨-, cut⟩ := good (z, (0, 0)) List.mem_cons_self
  rcases cut with inE | ⟨p, hp, q, hq, y, h⟩
  · rcases inE with h0 | h1
    · exact pos.ne' h0
    · exact lt.ne (show z = 1 from h1)
  · rw [Set.mem_singleton_iff] at hp hq
    subst hp hq
    simp [lowerCircularArcCrossing] at h

public theorem breakpointCentre_not_good (z h : ℝ) (nz : z ≠ 0) (E : Set ℝ) (R : ℝ) :
    ¬ GoodPieces {((0 : ℝ), (0 : ℝ))} E R [(h, (z, 0))] := by
  intro good
  have := (good (h, (z, 0)) List.mem_cons_self).1
  rw [Set.mem_singleton_iff, Prod.mk.injEq] at this
  exact nz this.1

public theorem mergeLowerEnvelopeLists_no_new_centre (wantMin : Bool) (lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ))) (hl : GoodPieces S E R left) (hr : GoodPieces S E R right)
    {c : ℝ × ℝ} (outside : c ∉ S) :
    ∀ p ∈ mergeLowerEnvelopeLists wantMin R lo left right, p.2 ≠ c :=
  fun p mem eq ↦ outside (eq ▸ (mergeLowerEnvelopeLists_good wantMin lo left right hl hr p mem).1)

#print axioms alignArcEnds_preserves
#print axioms lowerArcPairEnvelope_hi
#print axioms mergeLowerArcSpan_good
#print axioms resolveAlignedLowerArcs_good
#print axioms mergeLowerEnvelopeLists_good
#print axioms coalesceArcEnds_good
#print axioms mergeArcFieldMin_good
#print axioms mergeArcFieldMax_good
#print axioms foldArcChildMax_good
#print axioms foldArcChildMin_good
#print axioms ownArcFieldList_good
#print axioms buildRankArcCacheList_good
#print axioms lowerCircularArcCrossing_adm
#print axioms cuts_subset_adm
#print axioms GoodPieces.adm
#print axioms midpoint_adm
#print axioms lowerCircularArc_adm
#print axioms pairSampleHeight_adm
#print axioms redundantSubdivision_valid_not_good
#print axioms breakpointCentre_not_good
#print axioms mergeLowerEnvelopeLists_no_new_centre

end UDG.Ram.BaseNPEnvelope
