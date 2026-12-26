module

public import BeyondImp038DenseTreeAudit
public import BeyondImp038PersistentOrAudit

set_option autoImplicit false

namespace BeyondImp038PotentialBridge

open Finset BaselineAudit BeyondImp036Dense BeyondImp038DenseColumns BeyondImp038DenseTree
  BeyondImp038PersistentOr

@[expose] public def NodeOK38 (H h k : ℕ) : Prop := h ≤ H ∧ k < 2 ^ (H - h)

@[expose] public def StOK38 (H : ℕ) (st : PState) : Prop :=
  (∀ e ∈ st.dict, NodeOK38 H e.h e.k) ∧ ∀ c ∈ st.cache, NodeOK38 H c.h c.k

public theorem nodeOK_root38 (H : ℕ) : NodeOK38 H H 0 := ⟨le_rfl, by simp⟩

public theorem stOK_empty38 (H : ℕ) : StOK38 H PState.empty := by
  simp [StOK38, PState.empty]

public theorem nodeOK_children38 {H h k : ℕ} (hk : NodeOK38 H (h + 1) k) :
    NodeOK38 H h (2 * k) ∧ NodeOK38 H h (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := hk
  have e : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
    rw [← pow_succ']; congr 1; omega
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem internPair_ok38 {H h k l r : ℕ} {st : PState} (hs : StOK38 H st)
    (hk : NodeOK38 H (h + 1) k) : StOK38 H (internPair (h + 1) k l r st).2 := by
  unfold internPair
  split_ifs
  · exact hs
  · cases hd : dLook (h + 1) k l r st.dict with
    | some i => exact hs
    | none =>
      refine ⟨fun e he => ?_, hs.2⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact hk
      · exact hs.1 e he

public theorem orRec_node_domain38 {H : ℕ} (h : ℕ) :
    ∀ (k a b : ℕ) (st : PState), NodeOK38 H h k → StOK38 H st →
      StOK38 H (orRec h k a b st).st := by
  induction h with
  | zero =>
    intro k a b st hk hs
    cases hc : cLook 0 k a b st.cache with
    | some u =>
      have e : orRec 0 k a b st = ⟨u, st, 1⟩ := by simp [orRec, hc]
      rw [e]; exact hs
    | none =>
      have e : orRec 0 k a b st = ⟨bitOr a b, addCache 0 k a b (bitOr a b) st, 1⟩ := by
        simp [orRec, hc]
      rw [e]
      refine ⟨hs.1, fun c hcm => ?_⟩
      rcases List.mem_cons.1 hcm with rfl | hcm
      · exact hk
      · exact hs.2 c hcm
  | succ h ih =>
    intro k a b st hk hs
    cases hc : cLook (h + 1) k a b st.cache with
    | some u =>
      have e : orRec (h + 1) k a b st = ⟨u, st, 1⟩ := by simp [orRec, hc]
      rw [e]; exact hs
    | none =>
      obtain ⟨k0, k1⟩ := nodeOK_children38 hk
      set A := kids st.dict (h + 1) k a
      set B := kids st.dict (h + 1) k b
      have s0 := ih (2 * k) A.1 B.1 st k0 hs
      set r0 := orRec h (2 * k) A.1 B.1 st
      have s1 := ih (2 * k + 1) A.2 B.2 r0.st k1 s0
      set r1 := orRec h (2 * k + 1) A.2 B.2 r0.st
      have sp := internPair_ok38 (l := r0.out) (r := r1.out) s1 hk
      set p := internPair (h + 1) k r0.out r1.out r1.st
      have e : orRec (h + 1) k a b st =
          ⟨p.1, addCache (h + 1) k a b p.1 p.2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [orRec, hc]
        rfl
      rw [e]
      refine ⟨sp.1, fun c hcm => ?_⟩
      rcases List.mem_cons.1 hcm with rfl | hcm
      · exact hk
      · exact sp.2 c hcm

public theorem internD_node_domain38 {H : ℕ} (v : ℕ → Bool) (chg : List ℕ) (h : ℕ) :
    ∀ (k a : ℕ) (st : PState), NodeOK38 H h k → StOK38 H st →
      StOK38 H (internD v chg h k a st).st := by
  induction h with
  | zero =>
    intro k a st _ hs
    by_cases hany : chg.any (inBlk 0 k) = true
    · simp only [internD, hany, ite_true]; exact hs
    · simp only [internD, hany]; exact hs
  | succ h ih =>
    intro k a st hk hs
    cases hany : chg.any (inBlk (h + 1) k)
    · have e : internD v chg (h + 1) k a st = ⟨a, st, 1⟩ := by simp [internD, hany]
      rw [e]; exact hs
    · obtain ⟨k0, k1⟩ := nodeOK_children38 hk
      set A := kids st.dict (h + 1) k a
      have s0 := ih (2 * k) A.1 st k0 hs
      set r0 := internD v chg h (2 * k) A.1 st
      have s1 := ih (2 * k + 1) A.2 r0.st k1 s0
      set r1 := internD v chg h (2 * k + 1) A.2 r0.st
      have sp := internPair_ok38 (l := r0.out) (r := r1.out) s1 hk
      have e : internD v chg (h + 1) k a st =
          ⟨(internPair (h + 1) k r0.out r1.out r1.st).1,
            (internPair (h + 1) k r0.out r1.out r1.st).2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [internD, hany, ↓reduceIte]
        rfl
      rw [e]
      exact sp

public theorem step_node_domain38 (H : ℕ) (st : PState) (c : Call) (hs : StOK38 H st) :
    StOK38 H (step H st c).st := by
  unfold step internCol
  exact orRec_node_domain38 H 0 _ _ _ (nodeOK_root38 H)
    (internD_node_domain38 _ _ H 0 0 _ (nodeOK_root38 H)
      (internD_node_domain38 _ _ H 0 0 st (nodeOK_root38 H) hs))

public theorem run_node_domain38 (H : ℕ) (cs : List Call) :
    ∀ st : PState, StOK38 H st → StOK38 H (run H cs st).2.1 := by
  induction cs with
  | nil => intro st hs; exact hs
  | cons c cs ih =>
    intro st hs
    exact ih _ (step_node_domain38 H st c hs)

section Bridge

variable {V : Type*}

@[expose] public def rowBit38 (rows : List V) (f : V → Bool) (i : ℕ) : Bool :=
  match rows[i]? with
  | some s => f s
  | none => false

@[expose] public noncomputable def allowedCall38 (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (r : ℤ) (x : V) : Call :=
  ⟨rowBit38 rows (fun s ↦ (pairColumn G M₁ M₂ r x s).1),
    rowBit38 rows (fun s ↦ (pairColumn G M₁ M₂ r x s).2)⟩

@[expose] public noncomputable def allowedCalls38 (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (R : Finset ℤ) (C : Finset V) : List Call :=
  (R ×ˢ C).toList.map fun z ↦ allowedCall38 G M₁ M₂ rows z.1 z.2

public theorem allowedCall38_v (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (r : ℤ)
    (x : V) (i : ℕ) :
    (allowedCall38 G M₁ M₂ rows r x).v i =
      if hi : i < rows.length then
        (open Classical in decide (x ∈ signedTypedBall G M₁ r rows[i])) else false := by
  simp only [allowedCall38, rowBit38]
  split_ifs with hi
  · rw [List.getElem?_eq_getElem hi]; rfl
  · rw [List.getElem?_eq_none (by omega)]

public theorem allowedCall38_w (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (r : ℤ)
    (x : V) (i : ℕ) :
    (allowedCall38 G M₁ M₂ rows r x).w i =
      if hi : i < rows.length then
        (open Classical in decide (x ∈ signedTypedBall G M₂ r rows[i])) else false := by
  simp only [allowedCall38, rowBit38]
  split_ifs with hi
  · rw [List.getElem?_eq_getElem hi]; rfl
  · rw [List.getElem?_eq_none (by omega)]

public theorem mem_allowedCalls38 {G : SimpleGraph V} {M₁ M₂ : Set V} {rows : List V}
    {R : Finset ℤ} {C : Finset V} {q : Call} :
    q ∈ allowedCalls38 G M₁ M₂ rows R C ↔ ∃ r ∈ R, ∃ x ∈ C, allowedCall38 G M₁ M₂ rows r x = q := by
  simp only [allowedCalls38, List.mem_map, Finset.mem_toList, mem_product, Prod.exists]
  constructor
  · rintro ⟨r, x, ⟨hr, hx⟩, rfl⟩; exact ⟨r, hr, x, hx, rfl⟩
  · rintro ⟨r, hr, x, hx, rfl⟩; exact ⟨r, x, ⟨hr, hx⟩, rfl⟩

@[expose] public def readBlk38 (rows : List V) (h k : ℕ) (f : V → Bool × Bool) :
    List Bool × List Bool :=
  ((List.range (2 ^ h)).map fun i ↦ rowBit38 rows (fun s ↦ (f s).1) (k * 2 ^ h + i),
    (List.range (2 ^ h)).map fun i ↦ rowBit38 rows (fun s ↦ (f s).2) (k * 2 ^ h + i))

variable [DecidableEq V]

public theorem mem_treeBlock_of_getElem?38 {rows : List V} {h k i : ℕ} {s : V} (hi : i < 2 ^ h)
    (hs : rows[k * 2 ^ h + i]? = some s) : s ∈ treeBlock rows h k := by
  unfold treeBlock
  rw [List.mem_toFinset]
  apply List.mem_of_getElem? (i := i)
  simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop]
  exact hs

theorem rowBit_restricted38 (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (r : ℤ) (x : V)
    {h k i : ℕ} (hi : i < 2 ^ h) (proj : Bool × Bool → Bool) :
    rowBit38 rows (fun s ↦ proj (restrictedPairColumn G M₁ M₂ (treeBlock rows h k) r x s))
      (k * 2 ^ h + i) = rowBit38 rows (fun s ↦ proj (pairColumn G M₁ M₂ r x s)) (k * 2 ^ h + i) := by
  unfold rowBit38
  cases hs : rows[k * 2 ^ h + i]? with
  | none => rfl
  | some s =>
    simp [restrictedPairColumn, mem_treeBlock_of_getElem?38 hi hs]

public theorem blk_allowedCall38 (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (r : ℤ)
    (x : V) (h k : ℕ) :
    (blk (allowedCall38 G M₁ M₂ rows r x).v h k, blk (allowedCall38 G M₁ M₂ rows r x).w h k) =
      readBlk38 rows h k (restrictedPairColumn G M₁ M₂ (treeBlock rows h k) r x) := by
  simp only [readBlk38, blk, allowedCall38, Prod.mk.injEq]
  constructor
  · apply List.map_congr_left
    intro i hi
    exact (rowBit_restricted38 G M₁ M₂ rows r x (List.mem_range.1 hi) Prod.fst).symm
  · apply List.map_congr_left
    intro i hi
    exact (rowBit_restricted38 G M₁ M₂ rows r x (List.mem_range.1 hi) Prod.snd).symm

public theorem projectedCalls_card_le_pairColumns38 (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (R : Finset ℤ) (C : Finset V) (h k : ℕ) :
    ((allowedCalls38 G M₁ M₂ rows R C).map fun q ↦ (blk q.v h k, blk q.w h k)).toFinset.card ≤
      (pairColumns G M₁ M₂ (treeBlock rows h k) R C).card := by
  classical
  calc _ ≤ ((pairColumns G M₁ M₂ (treeBlock rows h k) R C).image (readBlk38 rows h k)).card := by
        apply card_le_card
        intro z hz
        simp only [List.mem_toFinset, List.mem_map] at hz
        obtain ⟨q, hq, rfl⟩ := hz
        obtain ⟨r, hr, x, hx, rfl⟩ := mem_allowedCalls38.1 hq
        rw [mem_image]
        exact ⟨_, mem_pairColumns.mpr ⟨r, hr, x, hx, rfl⟩, (blk_allowedCall38 ..).symm⟩
    _ ≤ _ := card_image_le

public theorem length_le_of_treeBlock_empty38 {rows : List V} {h k : ℕ}
    (he : ¬ (treeBlock rows h k).Nonempty) : rows.length ≤ k * 2 ^ h := by
  rw [not_nonempty_iff_eq_empty, treeBlock, List.toFinset_eq_empty_iff, List.take_eq_nil_iff]
    at he
  rcases he with he | he
  · exact absurd he (by positivity)
  · exact List.drop_eq_nil_iff.1 he

public theorem projectedCalls_card_le_one_of_empty38 (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (R : Finset ℤ) (C : Finset V) {h k : ℕ}
    (he : ¬ (treeBlock rows h k).Nonempty) :
    ((allowedCalls38 G M₁ M₂ rows R C).map fun q ↦ (blk q.v h k, blk q.w h k)).toFinset.card ≤ 1 := by
  have hlen := length_le_of_treeBlock_empty38 he
  have zero : ∀ q ∈ allowedCalls38 G M₁ M₂ rows R C,
      (blk q.v h k, blk q.w h k) = (blk (fun _ ↦ false) h k, blk (fun _ ↦ false) h k) := by
    intro q hq
    obtain ⟨r, -, x, -, rfl⟩ := mem_allowedCalls38.1 hq
    have pad : ∀ j, rows[k * 2 ^ h + j]? = none := fun j ↦ List.getElem?_eq_none (by omega)
    rw [Prod.mk.injEq, blk_eq_iff, blk_eq_iff]
    exact ⟨fun j _ ↦ by simp [allowedCall38, rowBit38, pad j],
      fun j _ ↦ by simp [allowedCall38, rowBit38, pad j]⟩
  rw [card_le_one]
  intro a ha b hb
  simp only [List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨q', hq', rfl⟩ := hb
  rw [zero q hq, zero q' hq']

end Bridge

section Count

variable {V : Type*} [DecidableEq V]

@[expose] public def realEntries38 (rows : List V) (st : PState) : ℕ :=
  (st.cache.filter fun c ↦ (treeBlock rows c.h c.k).Nonempty).length

@[expose] public def padEntries38 (rows : List V) (st : PState) : ℕ :=
  (st.cache.filter fun c ↦ ¬ (treeBlock rows c.h c.k).Nonempty).length

public theorem cache_length_eq38 (rows : List V) (st : PState) :
    st.cache.length = realEntries38 rows st + padEntries38 rows st := by
  rw [realEntries38, padEntries38, List.length_eq_length_filter_add
    (fun c : CEnt ↦ decide (treeBlock rows c.h c.k).Nonempty)]
  congr 2

omit [DecidableEq V] in

theorem length_le_sum_fibers38 {α β : Type*} [DecidableEq β] (L : List α) (f : α → β)
    (S : Finset β) (hS : ∀ a ∈ L, f a ∈ S) :
    L.length ≤ ∑ b ∈ S, (L.filter fun a ↦ f a = b).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun a' ha' ↦ hS a' (List.mem_cons_of_mem _ ha')
    have hsum : ∑ b ∈ S, ((a :: L).filter fun a ↦ f a = b).length =
        ∑ b ∈ S, ((if f a = b then 1 else 0) + (L.filter fun a ↦ f a = b).length) := by
      apply sum_congr rfl
      intro b _
      by_cases hb : f a = b
      · simp [hb]; omega
      · simp [hb]
    rw [hsum, sum_add_distrib, sum_ite_eq]
    simp only [hS a List.mem_cons_self, ite_true, List.length_cons]
    omega

omit [DecidableEq V] in
theorem filter3_le_node38 (cs : List CEnt) (P : CEnt → Prop) [DecidablePred P] (h k : ℕ) :
    (((cs.filter fun c ↦ P c).filter fun c ↦ c.h = h).filter fun c ↦ c.k = k).length ≤
      (cs.filter fun c ↦ c.h = h ∧ c.k = k).length := by
  rw [List.filter_filter, List.filter_filter, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro c _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  tauto

theorem entries_le_nodes38 {H : ℕ} {st : PState} (P : CEnt → Prop) [DecidablePred P]
    (S : ℕ → Finset ℕ) (hok : ∀ c ∈ st.cache, NodeOK38 H c.h c.k)
    (hS : ∀ c ∈ st.cache, P c → c.k ∈ S c.h) :
    (st.cache.filter fun c ↦ P c).length ≤
      ∑ h ∈ range (H + 1), ∑ k ∈ S h, (st.cache.filter fun c ↦ c.h = h ∧ c.k = k).length := by
  refine (length_le_sum_fibers38 _ (fun c ↦ c.h) (range (H + 1)) ?_).trans
    (sum_le_sum fun h _ ↦ ?_)
  · intro c hc
    have := (hok c (List.mem_filter.1 hc).1).1
    rw [mem_range]; omega
  refine (length_le_sum_fibers38 _ (fun c ↦ c.k) (S h) ?_).trans
    (sum_le_sum fun k _ ↦ filter3_le_node38 st.cache P h k)
  intro c hc
  obtain ⟨hc1, hch⟩ := List.mem_filter.1 hc
  obtain ⟨hcm, hP⟩ := List.mem_filter.1 hc1
  simp only [decide_eq_true_eq] at hch hP
  subst hch
  exact hS c hcm hP

theorem node_le_pairColumns38 {G : SimpleGraph V} {M₁ M₂ : Set V} {rows : List V}
    {R : Finset ℤ} {C : Finset V} {st : PState} (g : Good (allowedCalls38 G M₁ M₂ rows R C) st)
    (h k : ℕ) :
    (st.cache.filter fun c ↦ c.h = h ∧ c.k = k).length ≤
      (pairColumns G M₁ M₂ (treeBlock rows h k) R C).card :=
  (cache_node_card_le g h k).trans (projectedCalls_card_le_pairColumns38 G M₁ M₂ rows R C h k)

public theorem realEntries_le_treeColumnSum38 {G : SimpleGraph V} {M₁ M₂ : Set V}
    {rows : List V} {H : ℕ} {R : Finset ℤ} {C : Finset V} {st : PState}
    (g : Good (allowedCalls38 G M₁ M₂ rows R C) st)
    (hok : ∀ c ∈ st.cache, NodeOK38 H c.h c.k) :
    realEntries38 rows st ≤ treeColumnSum G M₁ M₂ rows H R C := by
  unfold realEntries38 treeColumnSum
  refine (entries_le_nodes38 (H := H) (fun c ↦ (treeBlock rows c.h c.k).Nonempty)
    (fun h ↦ (range (2 ^ (H - h))).filter fun k ↦ (treeBlock rows h k).Nonempty) hok ?_).trans
    (sum_le_sum fun h _ ↦ sum_le_sum fun k _ ↦ node_le_pairColumns38 g h k)
  intro c hc hP
  exact mem_filter.2 ⟨mem_range.2 (hok c hc).2, hP⟩

omit [DecidableEq V] in
theorem sum_pow_two_sub38 (H : ℕ) : ∑ h ∈ range (H + 1), 2 ^ (H - h) + 1 = 2 ^ (H + 1) := by
  have e : ∑ h ∈ range (H + 1), 2 ^ (H - h) = ∑ j ∈ range (H + 1), 2 ^ j := by
    rw [← sum_range_reflect (fun j ↦ 2 ^ j) (H + 1)]
    apply sum_congr rfl
    intro h hh
    congr 1
  rw [e]
  clear e
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ, pow_succ 2 (H + 1)]; omega

public theorem padEntries_le38 {G : SimpleGraph V} {M₁ M₂ : Set V} {rows : List V} {H : ℕ}
    {R : Finset ℤ} {C : Finset V} {st : PState} (g : Good (allowedCalls38 G M₁ M₂ rows R C) st)
    (hok : ∀ c ∈ st.cache, NodeOK38 H c.h c.k) :
    padEntries38 rows st ≤ 2 ^ (H + 1) - 1 := by
  unfold padEntries38
  have hsum := sum_pow_two_sub38 H
  refine (entries_le_nodes38 (H := H) (fun c ↦ ¬ (treeBlock rows c.h c.k).Nonempty)
    (fun h ↦ (range (2 ^ (H - h))).filter fun k ↦ ¬ (treeBlock rows h k).Nonempty) hok ?_).trans ?_
  · intro c hc hP
    exact mem_filter.2 ⟨mem_range.2 (hok c hc).2, hP⟩
  · calc _ ≤ ∑ h ∈ range (H + 1), ∑ _k ∈ (range (2 ^ (H - h))).filter
            (fun k ↦ ¬ (treeBlock rows h k).Nonempty), 1 := by
          refine sum_le_sum fun h _ ↦ sum_le_sum fun k hk ↦ ?_
          exact (cache_node_card_le g h k).trans
            (projectedCalls_card_le_one_of_empty38 G M₁ M₂ rows R C (mem_filter.1 hk).2)
      _ ≤ ∑ h ∈ range (H + 1), 2 ^ (H - h) := by
          refine sum_le_sum fun h _ ↦ ?_
          rw [← card_eq_sum_ones]
          exact (card_filter_le _ _).trans (by simp)
      _ = 2 ^ (H + 1) - 1 := by omega

public theorem cache_length_le38 {G : SimpleGraph V} {M₁ M₂ : Set V} {rows : List V} {H : ℕ}
    {R : Finset ℤ} {C : Finset V} {st : PState} (g : Good (allowedCalls38 G M₁ M₂ rows R C) st)
    (hok : ∀ c ∈ st.cache, NodeOK38 H c.h c.k) :
    st.cache.length ≤ treeColumnSum G M₁ M₂ rows H R C + (2 ^ (H + 1) - 1) := by
  rw [cache_length_eq38 rows st]
  exact Nat.add_le_add (realEntries_le_treeColumnSum38 g hok) (padEntries_le38 g hok)

public theorem run_cache_le38 (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (H : ℕ)
    (R : Finset ℤ) (C : Finset V) (cs : List Call)
    (hcs : ∀ c ∈ cs, c ∈ allowedCalls38 G M₁ M₂ rows R C) :
    (run H cs PState.empty).2.1.cache.length ≤ treeColumnSum G M₁ M₂ rows H R C + (2 ^ (H + 1) - 1) ∧
    (run H cs PState.empty).2.2 ≤
      cs.length + 2 * (treeColumnSum G M₁ M₂ rows H R C + (2 ^ (H + 1) - 1)) := by
  have g := (run_spec (P := allowedCalls38 G M₁ M₂ rows R C) H cs PState.empty hcs
    (PState.empty_good _)).1
  have hok := (run_node_domain38 H cs PState.empty (stOK_empty38 H)).2
  have hc := cache_length_le38 g hok
  exact ⟨hc, (run_count H cs).trans (by omega)⟩

public theorem run_potential38 (G : SimpleGraph V) (M₁ M₂ : Set V) (rows : List V) (H : ℕ)
    (R : Finset ℤ) (C : Finset V) (cs : List Call) (st : PState)
    (hcs : ∀ c ∈ cs, c ∈ allowedCalls38 G M₁ M₂ rows R C)
    (g : Good (allowedCalls38 G M₁ M₂ rows R C) st) (hs : StOK38 H st) :
    (run H cs st).2.2 + 2 * st.cache.length ≤ cs.length + 2 * (run H cs st).2.1.cache.length ∧
    (run H cs st).2.1.cache.length ≤ treeColumnSum G M₁ M₂ rows H R C + (2 ^ (H + 1) - 1) ∧
    (run H cs st).2.2 + 2 * realEntries38 rows st ≤
      cs.length + 2 * realEntries38 rows (run H cs st).2.1 + 2 * (2 ^ (H + 1) - 1) := by
  obtain ⟨g', -, -, hcnt⟩ := run_spec (P := allowedCalls38 G M₁ M₂ rows R C) H cs st hcs g
  have hok := (run_node_domain38 H cs st hs).2
  have e0 := cache_length_eq38 rows st
  have e1 := cache_length_eq38 rows (run H cs st).2.1
  have hp := padEntries_le38 g' hok
  exact ⟨hcnt, cache_length_le38 g' hok, by omega⟩

end Count

section Namespaces

open BeyondImp036Partition BeyondImp035Partition

variable {n : ℕ}

public theorem pow_ell_succ_le38 (n : ℕ) : 2 ^ (Nat.clog 2 (n + 2) + 1) - 1 ≤ 4 * n + 7 := by
  have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
    simpa [Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n + 2) (by omega)
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ (Nat.clog 2 (n + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    rw [show Nat.clog 2 (n + 2) + 1 = (Nat.clog 2 (n + 2) - 1) + 2 by omega, pow_add]
    ring
  omega

public theorem namespaces_cache_le38 (ctx : Section74Context n) {L : StaticData74 n} {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') {D : ℕ} (hD : 1 ≤ D) (hn : n ≤ D ^ 8) (R : Finset ℤ)
    (st : Fin ctx.σ → Fin L.count → Fin L.G → PState)
    (hg : ∀ t p g, Good (allowedCalls38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
      (groupRows L p g) R (pieceGround74 ctx L p)) (st t p g))
    (hok : ∀ t p g, ∀ c ∈ (st t p g).cache, NodeOK38 (Nat.clog 2 (n + 2)) c.h c.k) :
    ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
        realEntries38 (groupRows L p g) (st t p g) ≤
      6400 * ctx.σ * (Nat.clog 2 (n + 2) + 1) * n * D ^ 7 ∧
    ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D, (st t p g).cache.length ≤
      6400 * ctx.σ * (Nat.clog 2 (n + 2) + 1) * n * D ^ 7 +
        ctx.σ * (selected35 ctx L).card * (denseGroups L D).card *
          (2 ^ (Nat.clog 2 (n + 2) + 1) - 1) := by
  set ℓ := Nat.clog 2 (n + 2)
  have tot := (denseTreeTotal_le_ell ctx hv hD hn R).2
  have real : ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
      realEntries38 (groupRows L p g) (st t p g) ≤ denseTreeTotal ctx L D (groupRows L) ℓ R :=
    sum_le_sum fun t _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun g _ ↦
      realEntries_le_treeColumnSum38 (hg t p g) (hok t p g)
  refine ⟨real.trans tot, ?_⟩
  have pad : ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
      padEntries38 (groupRows L p g) (st t p g) ≤
        ctx.σ * (selected35 ctx L).card * (denseGroups L D).card * (2 ^ (ℓ + 1) - 1) := by
    calc _ ≤ ∑ _t : Fin ctx.σ, ∑ _p ∈ selected35 ctx L, ∑ _g ∈ denseGroups L D,
          (2 ^ (ℓ + 1) - 1) :=
          sum_le_sum fun t _ ↦ sum_le_sum fun p _ ↦ sum_le_sum fun g _ ↦
            padEntries_le38 (hg t p g) (hok t p g)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc _ = ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
        (realEntries38 (groupRows L p g) (st t p g) + padEntries38 (groupRows L p g) (st t p g)) :=
        sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ sum_congr rfl fun g _ ↦
          cache_length_eq38 _ _
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (real.trans tot) pad

end Namespaces

@[expose] public def falseCall38 : Call := ⟨fun _ ↦ false, fun _ ↦ false⟩

public theorem allowedCall38_radius_zero {V : Type*} (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (x : V) : allowedCall38 G M₁ M₂ rows 0 x = falseCall38 := by
  have hp : ∀ s, pairColumn G M₁ M₂ 0 x s = (false, false) := by
    intro s
    simp [pairColumn, signedTypedBall]
  simp only [allowedCall38, falseCall38, Call.mk.injEq]
  constructor <;> funext i <;> unfold rowBit38 <;> cases rows[i]? <;> simp [hp]

public theorem example_padding38 :
    (run 2 [falseCall38] PState.empty).2.1.cache.length = 7 ∧
    realEntries38 [()] (run 2 [falseCall38] PState.empty).2.1 = 3 ∧
    padEntries38 [()] (run 2 [falseCall38] PState.empty).2.1 = 4 := by
  decide

public theorem naive_cache_bound_false38 (M₁ M₂ : Set Unit) :
    allowedCalls38 (⊥ : SimpleGraph Unit) M₁ M₂ [()] {0} {()} = [falseCall38] ∧
    treeColumnSum (⊥ : SimpleGraph Unit) M₁ M₂ [()] 2 {0} {()} ≤ 3 ∧
    Good (allowedCalls38 (⊥ : SimpleGraph Unit) M₁ M₂ [()] {0} {()})
      (run 2 [falseCall38] PState.empty).2.1 ∧
    StOK38 2 (run 2 [falseCall38] PState.empty).2.1 ∧
    (run 2 [falseCall38] PState.empty).2.1.cache.length = 7 ∧
    ¬ (run 2 [falseCall38] PState.empty).2.1.cache.length ≤
      treeColumnSum (⊥ : SimpleGraph Unit) M₁ M₂ [()] 2 {0} {()} := by
  have hcalls : allowedCalls38 (⊥ : SimpleGraph Unit) M₁ M₂ [()] {0} {()} = [falseCall38] := by
    have : (({0} : Finset ℤ) ×ˢ ({()} : Finset Unit)).toList = [(0, ())] := by
      rw [singleton_product_singleton, toList_singleton]
    simp only [allowedCalls38, this, List.map_cons, List.map_nil, allowedCall38_radius_zero]
  have hsum : treeColumnSum (⊥ : SimpleGraph Unit) M₁ M₂ [()] 2 {0} {()} ≤ 3 := by
    unfold treeColumnSum
    calc _ ≤ ∑ h ∈ range (2 + 1), ∑ _k ∈ (range (2 ^ (2 - h))).filter
          (fun k ↦ (treeBlock [()] h k).Nonempty), 1 := by
          refine sum_le_sum fun h _ ↦ sum_le_sum fun k _ ↦ ?_
          rw [card_le_one]
          intro a ha b hb
          obtain ⟨r, hr, x, hx, rfl⟩ := mem_pairColumns.mp ha
          obtain ⟨r', hr', x', hx', rfl⟩ := mem_pairColumns.mp hb
          rw [mem_singleton] at hr hr'
          subst hr hr'
          rfl
      _ = 3 := by decide
  have hcs : ∀ c ∈ [falseCall38], c ∈ allowedCalls38 (⊥ : SimpleGraph Unit) M₁ M₂ [()] {0} {()} := by
    rw [hcalls]; exact fun c hc ↦ hc
  have g := (run_spec (P := allowedCalls38 (⊥ : SimpleGraph Unit) M₁ M₂ [()] {0} {()}) 2
    [falseCall38] PState.empty hcs (PState.empty_good _)).1
  have h7 := example_padding38.1
  exact ⟨hcalls, hsum, g, run_node_domain38 2 _ _ (stOK_empty38 2), h7, by omega⟩

end BeyondImp038PotentialBridge

#print axioms BeyondImp038PotentialBridge.orRec_node_domain38
#print axioms BeyondImp038PotentialBridge.internD_node_domain38
#print axioms BeyondImp038PotentialBridge.step_node_domain38
#print axioms BeyondImp038PotentialBridge.run_node_domain38
#print axioms BeyondImp038PotentialBridge.allowedCall38_v
#print axioms BeyondImp038PotentialBridge.blk_allowedCall38
#print axioms BeyondImp038PotentialBridge.projectedCalls_card_le_pairColumns38
#print axioms BeyondImp038PotentialBridge.projectedCalls_card_le_one_of_empty38
#print axioms BeyondImp038PotentialBridge.realEntries_le_treeColumnSum38
#print axioms BeyondImp038PotentialBridge.padEntries_le38
#print axioms BeyondImp038PotentialBridge.cache_length_le38
#print axioms BeyondImp038PotentialBridge.run_cache_le38
#print axioms BeyondImp038PotentialBridge.run_potential38
#print axioms BeyondImp038PotentialBridge.pow_ell_succ_le38
#print axioms BeyondImp038PotentialBridge.namespaces_cache_le38
#print axioms BeyondImp038PotentialBridge.example_padding38
#print axioms BeyondImp038PotentialBridge.naive_cache_bound_false38
