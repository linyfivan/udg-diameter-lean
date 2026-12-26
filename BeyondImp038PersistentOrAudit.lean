module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace BeyondImp038PersistentOr

public structure DEnt where
  h : ℕ
  k : ℕ
  l : ℕ
  r : ℕ
  id : ℕ
  deriving DecidableEq, Repr

public structure CEnt where
  h : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  deriving DecidableEq, Repr

public structure PState where
  dict : List DEnt
  cache : List CEnt
  fresh : ℕ
  deriving DecidableEq, Repr

@[expose] public def PState.empty : PState := ⟨[], [], 1⟩

public structure Res where
  out : ℕ
  st : PState
  cnt : ℕ

@[expose] public def ckey (c : CEnt) : ℕ × ℕ × ℕ × ℕ := (c.h, c.k, c.a, c.b)

@[expose] public def dLook (h k l r : ℕ) : List DEnt → Option ℕ
  | [] => none
  | e :: es => if e.h = h ∧ e.k = k ∧ e.l = l ∧ e.r = r then some e.id else dLook h k l r es

@[expose] public def dInv (h k i : ℕ) : List DEnt → Option (ℕ × ℕ)
  | [] => none
  | e :: es => if e.h = h ∧ e.k = k ∧ e.id = i then some (e.l, e.r) else dInv h k i es

@[expose] public def cLook (h k a b : ℕ) : List CEnt → Option ℕ
  | [] => none
  | c :: cs => if c.h = h ∧ c.k = k ∧ c.a = a ∧ c.b = b then some c.u else cLook h k a b cs

@[expose] public def kids (d : List DEnt) (h k a : ℕ) : ℕ × ℕ :=
  if a = 0 then (0, 0) else (dInv h k a d).getD (0, 0)

@[expose] public def internPair (h k l r : ℕ) (st : PState) : ℕ × PState :=
  if l = 0 ∧ r = 0 then (0, st) else
    match dLook h k l r st.dict with
    | some i => (i, st)
    | none => (st.fresh, { st with dict := ⟨h, k, l, r, st.fresh⟩ :: st.dict,
                                   fresh := st.fresh + 1 })

@[expose] public def addCache (h k a b u : ℕ) (st : PState) : PState :=
  { st with cache := ⟨h, k, a, b, u⟩ :: st.cache }

@[expose] public def bitOr (a b : ℕ) : ℕ := if a = 1 ∨ b = 1 then 1 else 0

@[expose] public def orRec : ℕ → ℕ → ℕ → ℕ → PState → Res
  | 0, k, a, b, st =>
    match cLook 0 k a b st.cache with
    | some u => ⟨u, st, 1⟩
    | none => ⟨bitOr a b, addCache 0 k a b (bitOr a b) st, 1⟩
  | h + 1, k, a, b, st =>
    match cLook (h + 1) k a b st.cache with
    | some u => ⟨u, st, 1⟩
    | none =>
      let r0 := orRec h (2 * k) (kids st.dict (h + 1) k a).1 (kids st.dict (h + 1) k b).1 st
      let r1 := orRec h (2 * k + 1) (kids st.dict (h + 1) k a).2 (kids st.dict (h + 1) k b).2
        r0.st
      let p := internPair (h + 1) k r0.out r1.out r1.st
      ⟨p.1, addCache (h + 1) k a b p.1 p.2, 1 + r0.cnt + r1.cnt⟩

@[expose] public def inBlk (h k i : ℕ) : Bool := decide (k * 2 ^ h ≤ i ∧ i < k * 2 ^ h + 2 ^ h)

@[expose] public def internD (v : ℕ → Bool) (chg : List ℕ) : ℕ → ℕ → ℕ → PState → Res
  | 0, k, a, st => if chg.any (inBlk 0 k) then ⟨if v k then 1 else 0, st, 1⟩ else ⟨a, st, 1⟩
  | h + 1, k, a, st =>
    if chg.any (inBlk (h + 1) k) then
      let r0 := internD v chg h (2 * k) (kids st.dict (h + 1) k a).1 st
      let r1 := internD v chg h (2 * k + 1) (kids st.dict (h + 1) k a).2 r0.st
      let p := internPair (h + 1) k r0.out r1.out r1.st
      ⟨p.1, p.2, 1 + r0.cnt + r1.cnt⟩
    else ⟨a, st, 1⟩

@[expose] public def chgRows (H : ℕ) (w v : ℕ → Bool) : List ℕ :=
  (List.range' 0 (2 ^ H)).filter (fun i => w i != v i)

@[expose] public def internCol (H : ℕ) (v : ℕ → Bool) (st : PState) : Res :=
  internD v (chgRows H (fun _ => false) v) H 0 0 st

public structure Call where
  v : ℕ → Bool
  w : ℕ → Bool

@[expose] public def orV (v w : ℕ → Bool) : ℕ → Bool := fun i => v i || w i

@[expose] public def step (H : ℕ) (st : PState) (c : Call) : Res :=
  let a := internCol H c.v st
  let b := internCol H c.w a.st
  orRec H 0 a.out b.out b.st

@[expose] public def run (H : ℕ) : List Call → PState → List ℕ × PState × ℕ
  | [], st => ([], st, 0)
  | c :: cs, st =>
    let r := step H st c
    let t := run H cs r.st
    (r.out :: t.1, t.2.1, r.cnt + t.2.2)

@[expose] public def dec (d : List DEnt) : ℕ → ℕ → ℕ → List Bool
  | 0, _, a => [a == 1]
  | h + 1, k, a =>
    dec d h (2 * k) (kids d (h + 1) k a).1 ++ dec d h (2 * k + 1) (kids d (h + 1) k a).2

@[expose] public def desc (d : List DEnt) : ℕ → ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, k, a, b => if a = b then ([], 1) else ([k], 1)
  | h + 1, k, a, b =>
    if a = b then ([], 1) else
      let r0 := desc d h (2 * k) (kids d (h + 1) k a).1 (kids d (h + 1) k b).1
      let r1 := desc d h (2 * k + 1) (kids d (h + 1) k a).2 (kids d (h + 1) k b).2
      (r0.1 ++ r1.1, 1 + r0.2 + r1.2)

@[expose] public def descAll (d : List DEnt) (H : ℕ) : List ℕ → ℕ
  | a :: b :: rest => (desc d H 0 a b).2 + descAll d H (b :: rest)
  | _ => 0

@[expose] public def hamAll (H : ℕ) : List (ℕ → Bool) → ℕ
  | v :: w :: rest => (chgRows H v w).length + hamAll H (w :: rest)
  | _ => 0

@[expose] public def internSeq (H : ℕ) : (ℕ → Bool) → ℕ → List (ℕ → Bool) → PState →
    List ℕ × PState × ℕ
  | _, _, [], st => ([], st, 0)
  | w, a, v :: vs, st =>
    let r := internD v (chgRows H w v) H 0 a st
    let t := internSeq H v r.out vs r.st
    (r.out :: t.1, t.2.1, r.cnt + t.2.2)

@[expose] public def blk (v : ℕ → Bool) (h k : ℕ) : List Bool :=
  (List.range (2 ^ h)).map (fun i => v (k * 2 ^ h + i))

public theorem blk_length (v : ℕ → Bool) (h k : ℕ) : (blk v h k).length = 2 ^ h := by
  simp [blk]

public theorem blk_zero (v : ℕ → Bool) (k : ℕ) : blk v 0 k = [v k] := by
  simp [blk]

public theorem blk_succ (v : ℕ → Bool) (h k : ℕ) :
    blk v (h + 1) k = blk v h (2 * k) ++ blk v h (2 * k + 1) := by
  unfold blk
  rw [pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro i _; congr 1; ring
  · apply List.map_congr_left; intro i _; simp only [Function.comp]; congr 1; ring

public theorem blk_eq_iff {v w : ℕ → Bool} {h k : ℕ} :
    blk v h k = blk w h k ↔ ∀ j < 2 ^ h, v (k * 2 ^ h + j) = w (k * 2 ^ h + j) := by
  simp [blk, List.map_inj_left]

public theorem blk_false (h k : ℕ) : blk (fun _ => false) h k = List.replicate (2 ^ h) false := by
  simp [blk, List.map_const']

public theorem getElem_blk (v : ℕ → Bool) (h k j : ℕ) (hj : j < (blk v h k).length) :
    (blk v h k)[j] = v (k * 2 ^ h + j) := by
  simp [blk]

theorem replicate_succ_split (h : ℕ) :
    List.replicate (2 ^ (h + 1)) false =
      List.replicate (2 ^ h) false ++ List.replicate (2 ^ h) false := by
  rw [pow_succ, Nat.mul_two, List.replicate_add]

theorem blk_orV_congr {v v' w w' : ℕ → Bool} {h k : ℕ} (hv : blk v h k = blk v' h k)
    (hw : blk w h k = blk w' h k) : blk (orV v w) h k = blk (orV v' w') h k := by
  rw [blk_eq_iff] at hv hw ⊢
  intro j hj
  simp [orV, hv j hj, hw j hj]

public inductive Rep (d : List DEnt) : ℕ → ℕ → ℕ → List Bool → Prop
  | leaf0 (k : ℕ) : Rep d 0 k 0 [false]
  | leaf1 (k : ℕ) : Rep d 0 k 1 [true]
  | zero (h k : ℕ) : Rep d (h + 1) k 0 (List.replicate (2 ^ (h + 1)) false)
  | node (h k : ℕ) (e : DEnt) (x y : List Bool) : e ∈ d → e.h = h + 1 → e.k = k →
      Rep d h (2 * k) e.l x → Rep d h (2 * k + 1) e.r y → Rep d (h + 1) k e.id (x ++ y)

public structure WF (d : List DEnt) (fr : ℕ) : Prop where
  pos : 0 < fr
  ent : ∀ e ∈ d, 0 < e.id ∧ e.id < fr ∧ (e.l ≠ 0 ∨ e.r ≠ 0)
  key : ∀ e ∈ d, ∀ e' ∈ d, e.h = e'.h → e.k = e'.k → e.l = e'.l → e.r = e'.r → e.id = e'.id
  idu : ∀ e ∈ d, ∀ e' ∈ d, e.h = e'.h → e.k = e'.k → e.id = e'.id → e.l = e'.l ∧ e.r = e'.r

public structure Ext (s t : PState) : Prop where
  dict : s.dict <:+ t.dict
  cache : s.cache <:+ t.cache
  fresh : s.fresh ≤ t.fresh

public theorem Ext.refl (s : PState) : Ext s s := ⟨List.suffix_refl _, List.suffix_refl _, le_rfl⟩

public theorem Ext.trans {s t u : PState} (h₁ : Ext s t) (h₂ : Ext t u) : Ext s u :=
  ⟨h₁.dict.trans h₂.dict, h₁.cache.trans h₂.cache, h₁.fresh.trans h₂.fresh⟩

public theorem rep_mono {d d' : List DEnt} (hsub : d ⊆ d') {h k a : ℕ} {x : List Bool}
    (hr : Rep d h k a x) : Rep d' h k a x := by
  induction hr with
  | leaf0 k => exact .leaf0 k
  | leaf1 k => exact .leaf1 k
  | zero h k => exact .zero h k
  | node h k e x y he hh hk _ _ ihl ihr => exact .node h k e x y (hsub he) hh hk ihl ihr

public theorem rep_length {d : List DEnt} {h k a : ℕ} {x : List Bool} (hr : Rep d h k a x) :
    x.length = 2 ^ h := by
  induction hr with
  | leaf0 => rfl
  | leaf1 => rfl
  | zero => simp
  | node h k e x y _ _ _ _ _ ihl ihr => rw [List.length_append, ihl, ihr, pow_succ]; omega

public theorem rep_zero (d : List DEnt) (h k : ℕ) : Rep d h k 0 (List.replicate (2 ^ h) false) := by
  cases h with
  | zero => exact .leaf0 k
  | succ h => exact .zero h k

theorem rep_leaf_inv {d : List DEnt} {k a : ℕ} {x : List Bool} (hr : Rep d 0 k a x) :
    (a = 0 ∧ x = [false]) ∨ (a = 1 ∧ x = [true]) := by
  cases hr with
  | leaf0 => exact Or.inl ⟨rfl, rfl⟩
  | leaf1 => exact Or.inr ⟨rfl, rfl⟩

theorem rep_succ_inv {d : List DEnt} {h k a : ℕ} {x : List Bool} (hr : Rep d (h + 1) k a x) :
    (a = 0 ∧ x = List.replicate (2 ^ (h + 1)) false) ∨
    ∃ e ∈ d, e.h = h + 1 ∧ e.k = k ∧ e.id = a ∧ ∃ x0 x1, x = x0 ++ x1 ∧
      Rep d h (2 * k) e.l x0 ∧ Rep d h (2 * k + 1) e.r x1 := by
  cases hr with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | node _ _ e x0 x1 he hh hk hl hr => exact Or.inr ⟨e, he, hh, hk, rfl, x0, x1, rfl, hl, hr⟩

public theorem rep_fun {d : List DEnt} {fr : ℕ} (wf : WF d fr) (h : ℕ) :
    ∀ {k a : ℕ} {x y : List Bool}, Rep d h k a x → Rep d h k a y → x = y := by
  induction h with
  | zero =>
    intro k a x y hx hy
    rcases rep_leaf_inv hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases rep_leaf_inv hy with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all
  | succ h ih =>
    intro k a x y hx hy
    rcases rep_succ_inv hx with ⟨rfl, rfl⟩ | ⟨e, he, hh, hk, rfl, x0, x1, rfl, hl, hr⟩ <;>
      rcases rep_succ_inv hy with ⟨h1, rfl⟩ | ⟨e', he', hh', hk', hid, y0, y1, rfl, hl', hr'⟩
    · rfl
    · exact absurd hid.symm (wf.ent e' he').1.ne
    · exact absurd h1 (wf.ent e he).1.ne'
    · obtain ⟨h1, h2⟩ := wf.idu e he e' he' (hh.trans hh'.symm) (hk.trans hk'.symm) hid.symm
      rw [ih hl (h1 ▸ hl'), ih hr (h2 ▸ hr')]

public theorem rep_inj {d : List DEnt} {fr : ℕ} (wf : WF d fr) (h : ℕ) :
    ∀ {k a b : ℕ} {x : List Bool}, Rep d h k a x → Rep d h k b x → a = b := by
  induction h with
  | zero =>
    intro k a b x hx hy
    rcases rep_leaf_inv hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases rep_leaf_inv hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  | succ h ih =>

    have zn : ∀ {k : ℕ} {e : DEnt}, e ∈ d → ∀ {y0 y1 : List Bool},
        List.replicate (2 ^ (h + 1)) false = y0 ++ y1 →
        Rep d h (2 * k) e.l y0 → Rep d h (2 * k + 1) e.r y1 → False := by
      intro k e he y0 y1 hy hl hr
      rw [replicate_succ_split] at hy
      obtain ⟨h0, h1⟩ := List.append_inj hy (by rw [rep_length hl]; simp)
      have := ih (h0 ▸ rep_zero d h (2 * k)) hl
      have := ih (h1 ▸ rep_zero d h (2 * k + 1)) hr
      rcases (wf.ent e he).2.2 with h | h <;> omega
    intro k a b x hx hy
    rcases rep_succ_inv hx with ⟨rfl, rfl⟩ | ⟨e, he, hh, hk, rfl, x0, x1, rfl, hl, hr⟩ <;>
      rcases rep_succ_inv hy with ⟨rfl, h1⟩ | ⟨e', he', hh', hk', rfl, y0, y1, hy, hl', hr'⟩
    · rfl
    · exact (zn he' hy (hk' ▸ hl') (hk' ▸ hr')).elim
    · exact (zn he h1.symm (hk ▸ hl) (hk ▸ hr)).elim
    · obtain ⟨h0, h1⟩ := List.append_inj hy (by rw [rep_length hl, rep_length hl'])
      subst h0 h1
      have e1 : e'.k = e.k := hk'.trans hk.symm
      exact wf.key e he e' he' (hh.trans hh'.symm) e1.symm (ih hl hl') (ih hr hr')

theorem dLook_some {h k l r i : ℕ} {d : List DEnt} (hs : dLook h k l r d = some i) :
    ∃ e ∈ d, e.h = h ∧ e.k = k ∧ e.l = l ∧ e.r = r ∧ e.id = i := by
  induction d with
  | nil => simp [dLook] at hs
  | cons e es ih =>
    simp only [dLook] at hs
    split_ifs at hs with hc
    · exact ⟨e, List.mem_cons_self .., hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Option.some.inj hs⟩
    · obtain ⟨e', he', h1⟩ := ih hs; exact ⟨e', List.mem_cons_of_mem _ he', h1⟩

theorem dLook_none {h k l r : ℕ} {d : List DEnt} (hs : dLook h k l r d = none) :
    ∀ e ∈ d, ¬ (e.h = h ∧ e.k = k ∧ e.l = l ∧ e.r = r) := by
  induction d with
  | nil => simp
  | cons e es ih =>
    simp only [dLook] at hs
    split_ifs at hs with hc
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hc
    · exact ih hs e' he'

theorem dInv_some {h k i : ℕ} {d : List DEnt} {p : ℕ × ℕ} (hs : dInv h k i d = some p) :
    ∃ e ∈ d, e.h = h ∧ e.k = k ∧ e.id = i ∧ p = (e.l, e.r) := by
  induction d with
  | nil => simp [dInv] at hs
  | cons e es ih =>
    simp only [dInv] at hs
    split_ifs at hs with hc
    · exact ⟨e, List.mem_cons_self .., hc.1, hc.2.1, hc.2.2, (Option.some.inj hs).symm⟩
    · obtain ⟨e', he', h1⟩ := ih hs; exact ⟨e', List.mem_cons_of_mem _ he', h1⟩

theorem dInv_none {h k i : ℕ} {d : List DEnt} (hs : dInv h k i d = none) :
    ∀ e ∈ d, ¬ (e.h = h ∧ e.k = k ∧ e.id = i) := by
  induction d with
  | nil => simp
  | cons e es ih =>
    simp only [dInv] at hs
    split_ifs at hs with hc
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hc
    · exact ih hs e' he'

theorem cLook_some {h k a b u : ℕ} {cs : List CEnt} (hs : cLook h k a b cs = some u) :
    ∃ c ∈ cs, c.h = h ∧ c.k = k ∧ c.a = a ∧ c.b = b ∧ c.u = u := by
  induction cs with
  | nil => simp [cLook] at hs
  | cons c cs ih =>
    simp only [cLook] at hs
    split_ifs at hs with hc
    · exact ⟨c, List.mem_cons_self .., hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Option.some.inj hs⟩
    · obtain ⟨c', hc', h1⟩ := ih hs; exact ⟨c', List.mem_cons_of_mem _ hc', h1⟩

theorem cLook_none {h k a b : ℕ} {cs : List CEnt} (hs : cLook h k a b cs = none) :
    ∀ c ∈ cs, ¬ (c.h = h ∧ c.k = k ∧ c.a = a ∧ c.b = b) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [cLook] at hs
    split_ifs at hs with hc
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hc
    · exact ih hs c' hc'

public theorem kids_of_mem {d : List DEnt} {fr : ℕ} (wf : WF d fr) {e : DEnt} (he : e ∈ d) :
    kids d e.h e.k e.id = (e.l, e.r) := by
  have hne : e.id ≠ 0 := (wf.ent e he).1.ne'
  simp only [kids, hne, ite_false]
  cases hs : dInv e.h e.k e.id d with
  | none => exact absurd ⟨rfl, rfl, rfl⟩ (dInv_none hs e he)
  | some p =>
    obtain ⟨e', he', h1, h2, h3, rfl⟩ := dInv_some hs
    obtain ⟨h4, h5⟩ := wf.idu e' he' e he h1 h2 h3
    simp [h4, h5]

theorem dLook_of_mem {d : List DEnt} {fr : ℕ} (wf : WF d fr) {e : DEnt} (he : e ∈ d) :
    dLook e.h e.k e.l e.r d = some e.id := by
  cases hs : dLook e.h e.k e.l e.r d with
  | none => exact absurd ⟨rfl, rfl, rfl, rfl⟩ (dLook_none hs e he)
  | some i =>
    obtain ⟨e', he', h1, h2, h3, h4, rfl⟩ := dLook_some hs
    rw [wf.key e' he' e he h1 h2 h3 h4]

theorem cLook_of_mem {cs : List CEnt} (nd : (cs.map ckey).Nodup) {c : CEnt} (hc : c ∈ cs) :
    cLook c.h c.k c.a c.b cs = some c.u := by
  cases hs : cLook c.h c.k c.a c.b cs with
  | none => exact absurd ⟨rfl, rfl, rfl, rfl⟩ (cLook_none hs c hc)
  | some u =>
    obtain ⟨c', hc', h1, h2, h3, h4, rfl⟩ := cLook_some hs
    rw [List.inj_on_of_nodup_map nd hc' hc (by simp [ckey, h1, h2, h3, h4])]

public theorem rep_split {d : List DEnt} {fr : ℕ} (wf : WF d fr) {h k a : ℕ}
    {x y : List Bool} (hr : Rep d (h + 1) k a (x ++ y)) (hx : x.length = 2 ^ h) :
    Rep d h (2 * k) (kids d (h + 1) k a).1 x ∧ Rep d h (2 * k + 1) (kids d (h + 1) k a).2 y := by
  rcases rep_succ_inv hr with ⟨rfl, h1⟩ | ⟨e, he, hh, hk, rfl, x0, x1, h1, hl, hr'⟩
  · rw [replicate_succ_split] at h1
    obtain ⟨rfl, rfl⟩ := List.append_inj h1 (by simp [hx])
    simp only [kids, ite_true]
    exact ⟨rep_zero d h _, rep_zero d h _⟩
  · obtain ⟨rfl, rfl⟩ := List.append_inj h1 (by rw [hx, rep_length hl])
    have := kids_of_mem wf he
    rw [hh, hk] at this
    rw [this]
    exact ⟨hl, hr'⟩

public theorem dec_of_rep {d : List DEnt} {fr : ℕ} (wf : WF d fr) (h : ℕ) :
    ∀ {k a : ℕ} {x : List Bool}, Rep d h k a x → dec d h k a = x := by
  induction h with
  | zero =>
    intro k a x hx
    rcases rep_leaf_inv hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | succ h ih =>
    intro k a x hx
    obtain ⟨x0, x1, rfl, hx0⟩ : ∃ x0 x1, x = x0 ++ x1 ∧ x0.length = 2 ^ h :=
      ⟨x.take (2 ^ h), x.drop (2 ^ h), (List.take_append_drop _ _).symm, by
        rw [List.length_take, rep_length hx, pow_succ]; omega⟩
    obtain ⟨h0, h1⟩ := rep_split wf hx hx0
    simp only [dec, ih h0, ih h1]

theorem wf_insert {d : List DEnt} {fr h k l r : ℕ} (wf : WF d fr) (hn : dLook h k l r d = none)
    (hlr : l ≠ 0 ∨ r ≠ 0) : WF (⟨h, k, l, r, fr⟩ :: d) (fr + 1) where
  pos := Nat.succ_pos _
  ent e he := by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨wf.pos, Nat.lt_succ_self _, hlr⟩
    · obtain ⟨h1, h2, h3⟩ := wf.ent e he; exact ⟨h1, by omega, h3⟩
  key e he e' he' := by
    have hn' := dLook_none hn
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · intros; rfl
    · intro h1 h2 h3 h4; exact absurd ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩ (hn' e' he')
    · intro h1 h2 h3 h4; exact absurd ⟨h1, h2, h3, h4⟩ (hn' e he)
    · exact wf.key e he e' he'
  idu e he e' he' := by
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · intros; exact ⟨rfl, rfl⟩
    · intro _ _ h3; have h3' : fr = e'.id := h3; have := (wf.ent e' he').2.1; omega
    · intro _ _ h3; have h3' : e.id = fr := h3; have := (wf.ent e he).2.1; omega
    · exact wf.idu e he e' he'

public theorem internPair_spec {h k l r : ℕ} {x y : List Bool} {st : PState}
    (wf : WF st.dict st.fresh) (hl : Rep st.dict h (2 * k) l x)
    (hr : Rep st.dict h (2 * k + 1) r y) :
    WF (internPair (h + 1) k l r st).2.dict (internPair (h + 1) k l r st).2.fresh ∧
    Ext st (internPair (h + 1) k l r st).2 ∧ (internPair (h + 1) k l r st).2.cache = st.cache ∧
    Rep (internPair (h + 1) k l r st).2.dict (h + 1) k (internPair (h + 1) k l r st).1 (x ++ y) ∧
    (internPair (h + 1) k l r st).2.dict.length ≤ st.dict.length + 1 := by
  unfold internPair
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := h0
    have hx := rep_fun wf h hl (rep_zero _ h _)
    have hy := rep_fun wf h hr (rep_zero _ h _)
    subst hx hy
    refine ⟨wf, Ext.refl _, rfl, ?_, by simp⟩
    rw [← replicate_succ_split]; exact .zero h k
  · cases hd : dLook (h + 1) k l r st.dict with
    | some i =>
      obtain ⟨e, he, h1, h2, rfl, rfl, rfl⟩ := dLook_some hd
      exact ⟨wf, Ext.refl _, rfl, .node h k e x y he h1 h2 hl hr, by simp⟩
    | none =>
      have hlr : l ≠ 0 ∨ r ≠ 0 := by omega
      refine ⟨wf_insert wf hd hlr, ⟨List.suffix_cons _ _, List.suffix_refl _, by simp⟩, rfl,
        ?_, by simp⟩
      exact .node h k ⟨h + 1, k, l, r, st.fresh⟩ x y (List.mem_cons_self ..) rfl rfl
        (rep_mono (List.subset_cons_self _ _) hl) (rep_mono (List.subset_cons_self _ _) hr)

@[expose] public def Disc (P : List Call) (d : List DEnt) (cs : List CEnt) : Prop :=
  ∀ c ∈ cs, ∃ q ∈ P, Rep d c.h c.k c.a (blk q.v c.h c.k) ∧ Rep d c.h c.k c.b (blk q.w c.h c.k) ∧
    Rep d c.h c.k c.u (blk (orV q.v q.w) c.h c.k)

public structure Good (P : List Call) (st : PState) : Prop where
  wf : WF st.dict st.fresh
  nd : (st.cache.map ckey).Nodup
  disc : Disc P st.dict st.cache

public theorem PState.empty_good (P : List Call) : Good P PState.empty where
  wf := ⟨Nat.one_pos, by simp [PState.empty], by simp [PState.empty], by simp [PState.empty]⟩
  nd := by simp [PState.empty]
  disc := by simp [Disc, PState.empty]

theorem good_of_dict {P : List Call} {s t : PState} (g : Good P s) (wf : WF t.dict t.fresh)
    (hsub : s.dict ⊆ t.dict) (hc : t.cache = s.cache) : Good P t where
  wf := wf
  nd := hc ▸ g.nd
  disc := by
    rw [hc]
    intro c hcm
    obtain ⟨q, hq, h1, h2, h3⟩ := g.disc c hcm
    exact ⟨q, hq, rep_mono hsub h1, rep_mono hsub h2, rep_mono hsub h3⟩

theorem nd_insert {cs : List CEnt} {h k a b u : ℕ} (nd : (cs.map ckey).Nodup)
    (hn : ∀ c ∈ cs, ¬ (c.h = h ∧ c.k = k ∧ c.a = a ∧ c.b = b)) :
    ((⟨h, k, a, b, u⟩ :: cs).map ckey).Nodup := by
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, nd⟩
  intro hm
  obtain ⟨c, hcm, hck⟩ := List.mem_map.1 hm
  simp only [ckey, Prod.mk.injEq] at hck
  exact hn c hcm hck

theorem orRec_hit {P : List Call} {q : Call} {st : PState} (g : Good P st) {h k a b u : ℕ}
    (hc : cLook h k a b st.cache = some u) (ha : Rep st.dict h k a (blk q.v h k))
    (hb : Rep st.dict h k b (blk q.w h k)) : Rep st.dict h k u (blk (orV q.v q.w) h k) := by
  obtain ⟨c, hcm, rfl, rfl, rfl, rfl, rfl⟩ := cLook_some hc
  obtain ⟨q', -, h1, h2, h3⟩ := g.disc c hcm
  rw [blk_orV_congr (rep_fun g.wf _ ha h1) (rep_fun g.wf _ hb h2)]
  exact h3

theorem rep_leaf_bit {d : List DEnt} {k a : ℕ} {p : Bool} (hr : Rep d 0 k a [p]) :
    a = if p then 1 else 0 := by
  rcases rep_leaf_inv hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all

theorem rep_bit (d : List DEnt) (k : ℕ) (p : Bool) : Rep d 0 k (if p then 1 else 0) [p] := by
  cases p
  · exact .leaf0 k
  · exact .leaf1 k

theorem bitOr_bits (p p' : Bool) :
    bitOr (if p then 1 else 0) (if p' then 1 else 0) = if (p || p') then 1 else 0 := by
  cases p <;> cases p' <;> rfl

public theorem orRec_spec {P : List Call} {q : Call} (hq : q ∈ P) (h : ℕ) :
    ∀ (k a b : ℕ) (st : PState), Good P st → Rep st.dict h k a (blk q.v h k) →
      Rep st.dict h k b (blk q.w h k) →
      Good P (orRec h k a b st).st ∧ Ext st (orRec h k a b st).st ∧
      Rep (orRec h k a b st).st.dict h k (orRec h k a b st).out (blk (orV q.v q.w) h k) ∧
      (orRec h k a b st).cnt + 2 * st.cache.length ≤
        1 + 2 * (orRec h k a b st).st.cache.length ∧
      (∀ c ∈ (orRec h k a b st).st.cache, c ∈ st.cache ∨ c.h ≤ h) := by
  induction h with
  | zero =>
    intro k a b st g ha hb
    cases hc : cLook 0 k a b st.cache with
    | some u =>
      have e : orRec 0 k a b st = ⟨u, st, 1⟩ := by simp [orRec, hc]
      rw [e]
      exact ⟨g, Ext.refl _, orRec_hit g hc ha hb, by simp, fun c hc => Or.inl hc⟩
    | none =>
      have e : orRec 0 k a b st = ⟨bitOr a b, addCache 0 k a b (bitOr a b) st, 1⟩ := by
        simp [orRec, hc]
      rw [e]
      have ha' := ha; have hb' := hb
      rw [blk_zero] at ha' hb'
      have hu : Rep st.dict 0 k (bitOr a b) (blk (orV q.v q.w) 0 k) := by
        rw [blk_zero, rep_leaf_bit ha', rep_leaf_bit hb', bitOr_bits]; exact rep_bit _ _ _
      refine ⟨⟨g.wf, nd_insert g.nd (cLook_none hc), ?_⟩,
        ⟨List.suffix_refl _, List.suffix_cons _ _, le_rfl⟩, hu, by simp [addCache], ?_⟩
      · intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact ⟨q, hq, ha, hb, hu⟩
        · exact g.disc c hcm
      · intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact Or.inr le_rfl
        · exact Or.inl hcm
  | succ h ih =>
    intro k a b st g ha hb
    cases hc : cLook (h + 1) k a b st.cache with
    | some u =>
      have e : orRec (h + 1) k a b st = ⟨u, st, 1⟩ := by simp [orRec, hc]
      rw [e]
      exact ⟨g, Ext.refl _, orRec_hit g hc ha hb, by simp, fun c hc => Or.inl hc⟩
    | none =>
      have hA := rep_split g.wf (blk_succ q.v h k ▸ ha) (blk_length _ _ _)
      have hB := rep_split g.wf (blk_succ q.w h k ▸ hb) (blk_length _ _ _)
      set A := kids st.dict (h + 1) k a with hAdef
      set B := kids st.dict (h + 1) k b with hBdef
      obtain ⟨g0, x0, r0rep, c0, n0⟩ := ih (2 * k) A.1 B.1 st g hA.1 hB.1
      set r0 := orRec h (2 * k) A.1 B.1 st with hr0
      obtain ⟨g1, x1, r1rep, c1, n1⟩ := ih (2 * k + 1) A.2 B.2 r0.st g0
        (rep_mono x0.dict.subset hA.2) (rep_mono x0.dict.subset hB.2)
      set r1 := orRec h (2 * k + 1) A.2 B.2 r0.st with hr1
      obtain ⟨pw, px, pc, prep, -⟩ := internPair_spec g1.wf (rep_mono x1.dict.subset r0rep) r1rep
      set p := internPair (h + 1) k r0.out r1.out r1.st with hp
      have e : orRec (h + 1) k a b st =
          ⟨p.1, addCache (h + 1) k a b p.1 p.2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [orRec, hc]
        rfl
      rw [e]
      have xs : Ext st p.2 := (x0.trans x1).trans px
      have xF : Ext p.2 (addCache (h + 1) k a b p.1 p.2) :=
        ⟨List.suffix_refl _, List.suffix_cons _ _, le_rfl⟩
      have hu : Rep p.2.dict (h + 1) k p.1 (blk (orV q.v q.w) (h + 1) k) := by
        rw [blk_succ]; exact prep
      have old : ∀ c ∈ p.2.cache, c ∈ st.cache ∨ c.h ≤ h := by
        intro c hcm
        rw [pc] at hcm
        rcases n1 c hcm with hcm | hle
        · exact n0 c hcm
        · exact Or.inr hle
      refine ⟨⟨pw, nd_insert (pc ▸ g1.nd) ?_, ?_⟩, xs.trans xF, hu, ?_, ?_⟩
      · intro c hcm hk
        rcases old c hcm with hcm | hle
        · exact cLook_none hc c hcm hk
        · omega
      · intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact ⟨q, hq, rep_mono xs.dict.subset ha, rep_mono xs.dict.subset hb, hu⟩
        · rw [pc] at hcm
          obtain ⟨q', hq', h1, h2, h3⟩ := g1.disc c hcm
          exact ⟨q', hq', rep_mono px.dict.subset h1, rep_mono px.dict.subset h2,
            rep_mono px.dict.subset h3⟩
      · simp only [addCache, List.length_cons, pc]
        omega
      · intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact Or.inr le_rfl
        · rcases old c hcm with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by omega)

theorem countP_inBlk_succ (h k : ℕ) (l : List ℕ) :
    l.countP (inBlk (h + 1) k) = l.countP (inBlk h (2 * k)) + l.countP (inBlk h (2 * k + 1)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons, ih]
    have e1 : k * (2 * 2 ^ h) = 2 * (k * 2 ^ h) := by ring
    have e2 : 2 * k * 2 ^ h = 2 * (k * 2 ^ h) := by ring
    have e3 : (2 * k + 1) * 2 ^ h = 2 * (k * 2 ^ h) + 2 ^ h := by ring
    have e4 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    simp only [inBlk, decide_eq_true_eq, e4, e1, e2, e3]
    generalize k * 2 ^ h = X
    generalize 2 ^ h = P
    split_ifs <;> omega

theorem blk_eq_of_noChg {v w : ℕ → Bool} {chg : List ℕ} {h k : ℕ}
    (hany : chg.any (inBlk h k) = false)
    (hchg : ∀ j < 2 ^ h, v (k * 2 ^ h + j) ≠ w (k * 2 ^ h + j) → k * 2 ^ h + j ∈ chg) :
    blk v h k = blk w h k := by
  rw [blk_eq_iff]
  intro j hj
  by_contra hne
  have := List.any_eq_false.1 hany _ (hchg j hj hne)
  simp [inBlk] at this
  omega

theorem chg_children {v w : ℕ → Bool} {chg : List ℕ} {h k : ℕ}
    (hchg : ∀ j < 2 ^ (h + 1), v (k * 2 ^ (h + 1) + j) ≠ w (k * 2 ^ (h + 1) + j) →
      k * 2 ^ (h + 1) + j ∈ chg) :
    (∀ j < 2 ^ h, v (2 * k * 2 ^ h + j) ≠ w (2 * k * 2 ^ h + j) → 2 * k * 2 ^ h + j ∈ chg) ∧
    (∀ j < 2 ^ h, v ((2 * k + 1) * 2 ^ h + j) ≠ w ((2 * k + 1) * 2 ^ h + j) →
      (2 * k + 1) * 2 ^ h + j ∈ chg) := by
  have e4 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  constructor
  · intro j hj hne
    have e : k * 2 ^ (h + 1) + j = 2 * k * 2 ^ h + j := by ring
    have := hchg j (by omega) (by rwa [e])
    rwa [e] at this
  · intro j hj hne
    have e : k * 2 ^ (h + 1) + (2 ^ h + j) = (2 * k + 1) * 2 ^ h + j := by ring
    have := hchg (2 ^ h + j) (by omega) (by rwa [e])
    rwa [e] at this

public theorem internD_spec (v w : ℕ → Bool) (chg : List ℕ) (h : ℕ) :
    ∀ (k a : ℕ) (st : PState), WF st.dict st.fresh → Rep st.dict h k a (blk w h k) →
      (∀ j < 2 ^ h, v (k * 2 ^ h + j) ≠ w (k * 2 ^ h + j) → k * 2 ^ h + j ∈ chg) →
      WF (internD v chg h k a st).st.dict (internD v chg h k a st).st.fresh ∧
      Ext st (internD v chg h k a st).st ∧ (internD v chg h k a st).st.cache = st.cache ∧
      Rep (internD v chg h k a st).st.dict h k (internD v chg h k a st).out (blk v h k) ∧
      (internD v chg h k a st).cnt ≤ 1 + 2 * h * chg.countP (inBlk h k) ∧
      (internD v chg h k a st).st.dict.length ≤
        st.dict.length + (internD v chg h k a st).cnt := by
  induction h with
  | zero =>
    intro k a st wf ha hchg
    cases hany : chg.any (inBlk 0 k)
    · have e : internD v chg 0 k a st = ⟨a, st, 1⟩ := by simp [internD, hany]
      rw [e, blk_eq_of_noChg hany hchg]
      exact ⟨wf, Ext.refl _, rfl, ha, by simp, by simp⟩
    · have e : internD v chg 0 k a st = ⟨if v k then 1 else 0, st, 1⟩ := by
        simp [internD, hany]
      rw [e, blk_zero]
      exact ⟨wf, Ext.refl _, rfl, rep_bit _ _ _, by simp, by simp⟩
  | succ h ih =>
    intro k a st wf ha hchg
    cases hany : chg.any (inBlk (h + 1) k)
    · have e : internD v chg (h + 1) k a st = ⟨a, st, 1⟩ := by simp [internD, hany]
      rw [e, blk_eq_of_noChg hany hchg]
      exact ⟨wf, Ext.refl _, rfl, ha, Nat.le_add_right 1 _, by simp⟩
    · have hA := rep_split wf (blk_succ w h k ▸ ha) (blk_length _ _ _)
      obtain ⟨hc0, hc1⟩ := chg_children hchg
      set A := kids st.dict (h + 1) k a with hAdef
      obtain ⟨w0, x0, cc0, rep0, cnt0, len0⟩ := ih (2 * k) A.1 st wf hA.1 hc0
      set r0 := internD v chg h (2 * k) A.1 st with hr0
      obtain ⟨w1, x1, cc1, rep1, cnt1, len1⟩ :=
        ih (2 * k + 1) A.2 r0.st w0 (rep_mono x0.dict.subset hA.2) hc1
      set r1 := internD v chg h (2 * k + 1) A.2 r0.st with hr1
      obtain ⟨pw, px, pc, prep, plen⟩ := internPair_spec w1 (rep_mono x1.dict.subset rep0) rep1
      set p := internPair (h + 1) k r0.out r1.out r1.st with hp
      have e : internD v chg (h + 1) k a st = ⟨p.1, p.2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [internD, hany, ↓reduceIte]
        rfl
      rw [e]
      have hpos : 0 < chg.countP (inBlk (h + 1) k) :=
        List.countP_pos_iff.2 (List.any_eq_true.1 hany)
      have hsplit := countP_inBlk_succ h k chg
      refine ⟨pw, (x0.trans x1).trans px, pc.trans (cc1.trans cc0), by rw [blk_succ]; exact prep,
        ?_, by simp only; omega⟩
      simp only
      set n0 := chg.countP (inBlk h (2 * k))
      set n1 := chg.countP (inBlk h (2 * k + 1))
      have : 2 * (h + 1) * chg.countP (inBlk (h + 1) k) = 2 * h * n0 + 2 * h * n1 + 2 * (n0 + n1) := by
        rw [hsplit]; ring
      omega

public theorem internCol_spec (H : ℕ) (v : ℕ → Bool) (st : PState) (wf : WF st.dict st.fresh) :
    WF (internCol H v st).st.dict (internCol H v st).st.fresh ∧ Ext st (internCol H v st).st ∧
    (internCol H v st).st.cache = st.cache ∧
    Rep (internCol H v st).st.dict H 0 (internCol H v st).out (blk v H 0) := by
  have h0 : Rep st.dict H 0 0 (blk (fun _ => false) H 0) := by rw [blk_false]; exact rep_zero _ _ _
  have hchg : ∀ j < 2 ^ H, v (0 * 2 ^ H + j) ≠ false → 0 * 2 ^ H + j ∈ chgRows H (fun _ => false) v := by
    intro j hj hne
    simp only [chgRows, List.mem_filter, List.mem_range'_1]
    simp_all
  obtain ⟨a1, a2, a3, a4, -⟩ := internD_spec v (fun _ => false) _ H 0 0 st wf h0 hchg
  exact ⟨a1, a2, a3, a4⟩

public theorem step_spec {P : List Call} {c : Call} (hc : c ∈ P) (H : ℕ) (st : PState)
    (g : Good P st) :
    Good P (step H st c).st ∧ Ext st (step H st c).st ∧
    Rep (step H st c).st.dict H 0 (step H st c).out (blk (orV c.v c.w) H 0) ∧
    (step H st c).cnt + 2 * st.cache.length ≤ 1 + 2 * (step H st c).st.cache.length := by
  have ia := internCol_spec H c.v st g.wf
  have ib := internCol_spec H c.w (internCol H c.v st).st ia.1
  have hcache : (internCol H c.w (internCol H c.v st).st).st.cache = st.cache :=
    ib.2.2.1.trans ia.2.2.1
  have gb : Good P (internCol H c.w (internCol H c.v st).st).st :=
    good_of_dict g ib.1 (ia.2.1.trans ib.2.1).dict.subset hcache
  have r := orRec_spec hc H 0 _ _ _ gb (rep_mono ib.2.1.dict.subset ia.2.2.2) ib.2.2.2
  refine ⟨r.1, (ia.2.1.trans ib.2.1).trans r.2.1, r.2.2.1, ?_⟩
  have := r.2.2.2.1
  rw [hcache] at this
  exact this

public theorem run_spec {P : List Call} (H : ℕ) (cs : List Call) :
    ∀ (st : PState), (∀ c ∈ cs, c ∈ P) → Good P st →
      Good P (run H cs st).2.1 ∧ Ext st (run H cs st).2.1 ∧
      List.Forall₂ (fun u c => Rep (run H cs st).2.1.dict H 0 u (blk (orV c.v c.w) H 0))
        (run H cs st).1 cs ∧
      (run H cs st).2.2 + 2 * st.cache.length ≤ cs.length + 2 * (run H cs st).2.1.cache.length := by
  induction cs with
  | nil => intro st _ g; exact ⟨g, Ext.refl _, List.Forall₂.nil, by simp [run]⟩
  | cons c cs ih =>
    intro st hcs g
    obtain ⟨g1, x1, r1, c1⟩ := step_spec (hcs c List.mem_cons_self) H st g
    obtain ⟨g2, x2, r2, c2⟩ := ih (step H st c).st (fun c' h' => hcs c' (List.mem_cons_of_mem _ h')) g1
    refine ⟨g2, x1.trans x2, List.Forall₂.cons (rep_mono x2.dict.subset r1) r2, ?_⟩
    simp only [run, List.length_cons]
    omega

public theorem id_stable {s t : PState} (wf : WF t.dict t.fresh) (ext : Ext s t) {h k a b : ℕ}
    {x y : List Bool} (ha : Rep s.dict h k a x) (hb : Rep t.dict h k b y) : a = b ↔ x = y := by
  have ha' := rep_mono ext.dict.subset ha
  constructor
  · rintro rfl; exact rep_fun wf h ha' hb
  · rintro rfl; exact rep_inj wf h ha' hb

public theorem ext_preserves {P : List Call} {s t : PState} (g : Good P t) (ext : Ext s t) :
    (∀ e ∈ s.dict, dLook e.h e.k e.l e.r t.dict = some e.id ∧
      kids t.dict e.h e.k e.id = (e.l, e.r)) ∧
    ∀ c ∈ s.cache, cLook c.h c.k c.a c.b t.cache = some c.u := by
  refine ⟨fun e he => ?_, fun c hc => cLook_of_mem g.nd (ext.cache.subset hc)⟩
  have he' := ext.dict.subset he
  exact ⟨dLook_of_mem g.wf he', kids_of_mem g.wf he'⟩

public theorem run_out_canonical (H : ℕ) (cs : List Call) {u u' : ℕ} {c c' : Call}
    (hu : (u, c) ∈ (run H cs PState.empty).1.zip cs)
    (hu' : (u', c') ∈ (run H cs PState.empty).1.zip cs) :
    u = u' ↔ blk (orV c.v c.w) H 0 = blk (orV c'.v c'.w) H 0 := by
  obtain ⟨g, -, hf, -⟩ := run_spec (P := cs) H cs PState.empty (fun _ h => h)
    (PState.empty_good cs)
  exact id_stable g.wf (Ext.refl _) ((List.forall₂_iff_zip.1 hf).2 hu)
    ((List.forall₂_iff_zip.1 hf).2 hu')

theorem getElem?_blk (v : ℕ → Bool) (h k j : ℕ) (hj : j < 2 ^ h) :
    (blk v h k)[j]? = some (v (k * 2 ^ h + j)) := by
  simp [blk, hj]

public theorem run_exact (H : ℕ) (cs : List Call) {u : ℕ} {c : Call}
    (hu : (u, c) ∈ (run H cs PState.empty).1.zip cs) :
    dec (run H cs PState.empty).2.1.dict H 0 u = blk (orV c.v c.w) H 0 ∧
    ∀ i < 2 ^ H, (dec (run H cs PState.empty).2.1.dict H 0 u)[i]? = some (c.v i || c.w i) := by
  obtain ⟨g, -, hf, -⟩ := run_spec (P := cs) H cs PState.empty (fun _ h => h)
    (PState.empty_good cs)
  have hd := dec_of_rep g.wf H ((List.forall₂_iff_zip.1 hf).2 hu)
  refine ⟨hd, fun i hi => ?_⟩
  rw [hd, getElem?_blk _ _ _ _ hi]
  simp [orV]

public theorem run_disc (H : ℕ) (cs : List Call) :
    Disc cs (run H cs PState.empty).2.1.dict (run H cs PState.empty).2.1.cache :=
  (run_spec (P := cs) H cs PState.empty (fun _ h => h) (PState.empty_good cs)).1.disc

public theorem cache_node_card_le {P : List Call} {st : PState} (g : Good P st) (h k : ℕ) :
    (st.cache.filter (fun c => c.h = h ∧ c.k = k)).length ≤
      (P.map (fun q => (blk q.v h k, blk q.w h k))).toFinset.card := by
  set L := st.cache.filter (fun c => c.h = h ∧ c.k = k)
  let f : CEnt → List Bool × List Bool := fun c => (dec st.dict h k c.a, dec st.dict h k c.b)
  have hmem : ∀ c ∈ L, c ∈ st.cache ∧ c.h = h ∧ c.k = k := by
    intro c hc
    have := List.mem_filter.1 hc
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hfq : ∀ c ∈ L, ∃ q ∈ P, Rep st.dict h k c.a (blk q.v h k) ∧
      Rep st.dict h k c.b (blk q.w h k) ∧ f c = (blk q.v h k, blk q.w h k) := by
    intro c hc
    obtain ⟨hcm, rfl, rfl⟩ := hmem c hc
    obtain ⟨q, hq, h1, h2, -⟩ := g.disc c hcm
    exact ⟨q, hq, h1, h2, by simp only [f, dec_of_rep g.wf _ h1, dec_of_rep g.wf _ h2]⟩
  have hnd : (L.map f).Nodup := by
    refine List.Nodup.map_on ?_ ((List.Nodup.of_map ckey g.nd).filter _)
    intro c hc c' hc' hcc
    obtain ⟨q, -, a1, b1, f1⟩ := hfq c hc
    obtain ⟨q', -, a2, b2, f2⟩ := hfq c' hc'
    rw [f1, f2, Prod.mk.injEq] at hcc
    have ea := rep_inj g.wf h a1 (hcc.1 ▸ a2)
    have eb := rep_inj g.wf h b1 (hcc.2 ▸ b2)
    obtain ⟨m1, h1, k1⟩ := hmem c hc
    obtain ⟨m2, h2, k2⟩ := hmem c' hc'
    exact List.inj_on_of_nodup_map g.nd m1 m2 (by simp [ckey, h1, k1, h2, k2, ea, eb])
  calc L.length = (L.map f).length := (List.length_map _).symm
    _ = (L.map f).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro z hz
      simp only [List.mem_toFinset, List.mem_map] at hz ⊢
      obtain ⟨c, hc, rfl⟩ := hz
      obtain ⟨q, hq, -, -, hfc⟩ := hfq c hc
      exact ⟨q, hq, hfc.symm⟩

public theorem run_count (H : ℕ) (cs : List Call) :
    (run H cs PState.empty).2.2 ≤ cs.length + 2 * (run H cs PState.empty).2.1.cache.length := by
  have := (run_spec (P := cs) H cs PState.empty (fun _ h => h) (PState.empty_good cs)).2.2.2
  simpa [PState.empty] using this

theorem filter_nil_iff {v w : ℕ → Bool} {h k : ℕ} :
    (List.range' (k * 2 ^ h) (2 ^ h)).filter (fun i => v i != w i) = [] ↔
      blk v h k = blk w h k := by
  rw [List.filter_eq_nil_iff, blk_eq_iff]
  constructor
  · intro H j hj
    have := H (k * 2 ^ h + j) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    simpa using this
  · intro H i hi
    obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
    have := H (i - k * 2 ^ h) (by omega)
    rw [Nat.add_sub_cancel' h1] at this
    simp [this]

public theorem desc_spec {d : List DEnt} {fr : ℕ} (wf : WF d fr) {v w : ℕ → Bool} (h : ℕ) :
    ∀ {k a b : ℕ}, Rep d h k a (blk v h k) → Rep d h k b (blk w h k) →
      (desc d h k a b).1 = (List.range' (k * 2 ^ h) (2 ^ h)).filter (fun i => v i != w i) ∧
      (desc d h k a b).2 ≤ 1 + 2 * h * (desc d h k a b).1.length := by
  induction h with
  | zero =>
    intro k a b ha hb
    by_cases hab : a = b
    · subst hab
      have := filter_nil_iff.2 (rep_fun wf 0 ha hb)
      simp only [desc, ite_true, this]
      simp
    · have hne : v k ≠ w k := by
        intro he
        exact hab (rep_inj wf 0 ha (by rw [blk_zero] at hb ⊢; rw [he]; exact hb))
      simp only [desc, hab, ite_false]
      simp [hne]
  | succ h ih =>
    intro k a b ha hb
    by_cases hab : a = b
    · subst hab
      have := filter_nil_iff.2 (rep_fun wf _ ha hb)
      simp only [desc, ite_true, this]
      simp
    · have hA := rep_split wf (blk_succ v h k ▸ ha) (blk_length _ _ _)
      have hB := rep_split wf (blk_succ w h k ▸ hb) (blk_length _ _ _)
      obtain ⟨e0, v0⟩ := ih hA.1 hB.1
      obtain ⟨e1, v1⟩ := ih hA.2 hB.2
      have hsplit : List.range' (k * 2 ^ (h + 1)) (2 ^ (h + 1)) =
          List.range' (2 * k * 2 ^ h) (2 ^ h) ++ List.range' ((2 * k + 1) * 2 ^ h) (2 ^ h) := by
        have f1 : k * 2 ^ (h + 1) = 2 * k * 2 ^ h := by ring
        have f2 : 2 * k * 2 ^ h + 2 ^ h = (2 * k + 1) * 2 ^ h := by ring
        have f3 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
        rw [f1, f3, ← List.range'_append_1, f2]
      have hres : (desc d (h + 1) k a b).1 =
          (desc d h (2 * k) (kids d (h + 1) k a).1 (kids d (h + 1) k b).1).1 ++
          (desc d h (2 * k + 1) (kids d (h + 1) k a).2 (kids d (h + 1) k b).2).1 := by
        simp only [desc, hab, ite_false]
      have hcnt : (desc d (h + 1) k a b).2 =
          1 + (desc d h (2 * k) (kids d (h + 1) k a).1 (kids d (h + 1) k b).1).2 +
          (desc d h (2 * k + 1) (kids d (h + 1) k a).2 (kids d (h + 1) k b).2).2 := by
        simp only [desc, hab, ite_false]
      have hfe : (desc d (h + 1) k a b).1 =
          (List.range' (k * 2 ^ (h + 1)) (2 ^ (h + 1))).filter (fun i => v i != w i) := by
        rw [hres, e0, e1, hsplit, List.filter_append]
      refine ⟨hfe, ?_⟩
      have hpos : 1 ≤ (desc d (h + 1) k a b).1.length := by
        rw [hfe, Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff, filter_nil_iff]
        intro heq
        exact hab (rep_inj wf _ ha (heq ▸ hb))
      rw [hcnt]
      rw [hres, List.length_append] at hpos ⊢
      set d0 := (desc d h (2 * k) (kids d (h + 1) k a).1 (kids d (h + 1) k b).1).1.length
      set d1 := (desc d h (2 * k + 1) (kids d (h + 1) k a).2 (kids d (h + 1) k b).2).1.length
      have : 2 * (h + 1) * (d0 + d1) = 2 * h * d0 + 2 * h * d1 + 2 * (d0 + d1) := by ring
      omega

public theorem descAll_le {d : List DEnt} {fr : ℕ} (wf : WF d fr) (H : ℕ) :
    ∀ (ids : List ℕ) (cols : List (ℕ → Bool)),
      List.Forall₂ (fun a v => Rep d H 0 a (blk v H 0)) ids cols →
      descAll d H ids ≤ ids.length + 2 * H * hamAll H cols := by
  intro ids
  induction ids with
  | nil => intro cols _; simp [descAll]
  | cons a t ih =>
    intro cols hf
    cases t with
    | nil => simp [descAll]
    | cons b rest =>
      obtain ⟨v, w, rest', rfl, hva, hwb, hrest⟩ : ∃ v w rest', cols = v :: w :: rest' ∧
          Rep d H 0 a (blk v H 0) ∧ Rep d H 0 b (blk w H 0) ∧
          List.Forall₂ (fun a v => Rep d H 0 a (blk v H 0)) rest rest' := by
        rcases hf with _ | ⟨hva, hf'⟩
        rcases hf' with _ | ⟨hwb, hrest⟩
        exact ⟨_, _, _, rfl, hva, hwb, hrest⟩
      have ih' := ih (w :: rest') (List.Forall₂.cons hwb hrest)
      obtain ⟨e, vb⟩ := desc_spec wf H hva hwb
      have hc : (desc d H 0 a b).1.length = (chgRows H v w).length := by
        rw [e]; simp [chgRows]
      simp only [descAll, hamAll, List.length_cons] at ih' ⊢
      rw [hc] at vb
      have : 2 * H * ((chgRows H v w).length + hamAll H (w :: rest')) =
          2 * H * (chgRows H v w).length + 2 * H * hamAll H (w :: rest') := by ring
      omega

public theorem internSeq_spec (H : ℕ) (vs : List (ℕ → Bool)) :
    ∀ (w : ℕ → Bool) (a : ℕ) (st : PState), WF st.dict st.fresh → Rep st.dict H 0 a (blk w H 0) →
      WF (internSeq H w a vs st).2.1.dict (internSeq H w a vs st).2.1.fresh ∧
      Ext st (internSeq H w a vs st).2.1 ∧ (internSeq H w a vs st).2.1.cache = st.cache ∧
      List.Forall₂ (fun u v => Rep (internSeq H w a vs st).2.1.dict H 0 u (blk v H 0))
        (internSeq H w a vs st).1 vs ∧
      (internSeq H w a vs st).2.2 ≤ vs.length + 2 * H * hamAll H (w :: vs) ∧
      (internSeq H w a vs st).2.1.dict.length ≤ st.dict.length + (internSeq H w a vs st).2.2 := by
  induction vs with
  | nil => intro w a st wf _; simp [internSeq, hamAll, wf, Ext.refl]
  | cons v vs ih =>
    intro w a st wf ha
    have hchg : ∀ j < 2 ^ H, v (0 * 2 ^ H + j) ≠ w (0 * 2 ^ H + j) →
        0 * 2 ^ H + j ∈ chgRows H w v := by
      intro j hj hne
      simp only [chgRows, List.mem_filter, List.mem_range'_1, bne_iff_ne]
      simp only [zero_mul, zero_add] at hne ⊢
      exact ⟨⟨Nat.zero_le _, hj⟩, Ne.symm hne⟩
    obtain ⟨w1, x1, c1, r1, n1, l1⟩ := internD_spec v w (chgRows H w v) H 0 a st wf ha hchg
    obtain ⟨w2, x2, c2, r2, n2, l2⟩ := ih v _ _ w1 r1
    have hcount : (chgRows H w v).countP (inBlk H 0) = (chgRows H w v).length := by
      rw [List.countP_eq_length]
      intro i hi
      simp only [chgRows, List.mem_filter, List.mem_range'_1] at hi
      simp [inBlk]; omega
    rw [hcount] at n1
    refine ⟨w2, x1.trans x2, c2.trans c1, List.Forall₂.cons (rep_mono x2.dict.subset r1) r2, ?_, ?_⟩
    · simp only [internSeq, hamAll, List.length_cons]
      have : 2 * H * ((chgRows H w v).length + hamAll H (v :: vs)) =
          2 * H * (chgRows H w v).length + 2 * H * hamAll H (v :: vs) := by ring
      omega
    · simp only [internSeq]
      omega

@[expose] public def exV : ℕ → Bool := fun i => i == 0

@[expose] public def exW : ℕ → Bool := fun i => i == 1

@[expose] public def exCalls : List Call := [⟨exV, exW⟩, ⟨exW, exV⟩]

public theorem example_run :
    (internCol 2 exV PState.empty).out = 2 ∧ (internCol 2 exW (internCol 2 exV PState.empty).st).out = 4 ∧
    (run 2 exCalls PState.empty).1 = [6, 6] ∧
    dec (run 2 exCalls PState.empty).2.1.dict 2 0 6 = [true, true, false, false] ∧
    cLook 1 1 0 0 (step 2 PState.empty ⟨exV, exW⟩).st.cache = some 0 ∧
    (step 2 PState.empty ⟨exV, exW⟩).cnt = 7 ∧
    (step 2 PState.empty ⟨exV, exW⟩).st.cache.length = 7 ∧
    (run 2 exCalls PState.empty).2.2 = 12 ∧
    (run 2 exCalls PState.empty).2.1.cache.length = 11 ∧
    (run 2 exCalls PState.empty).2.1.dict.length = 6 ∧
    cLook 2 0 2 4 (run 2 exCalls PState.empty).2.1.cache = some 6 ∧
    cLook 2 0 4 2 (run 2 exCalls PState.empty).2.1.cache = some 6 := by
  decide

end BeyondImp038PersistentOr

#print axioms BeyondImp038PersistentOr.rep_fun
#print axioms BeyondImp038PersistentOr.rep_inj
#print axioms BeyondImp038PersistentOr.id_stable
#print axioms BeyondImp038PersistentOr.kids_of_mem
#print axioms BeyondImp038PersistentOr.rep_split
#print axioms BeyondImp038PersistentOr.internPair_spec
#print axioms BeyondImp038PersistentOr.orRec_spec
#print axioms BeyondImp038PersistentOr.step_spec
#print axioms BeyondImp038PersistentOr.run_spec
#print axioms BeyondImp038PersistentOr.run_out_canonical
#print axioms BeyondImp038PersistentOr.run_exact
#print axioms BeyondImp038PersistentOr.ext_preserves
#print axioms BeyondImp038PersistentOr.run_disc
#print axioms BeyondImp038PersistentOr.cache_node_card_le
#print axioms BeyondImp038PersistentOr.run_count
#print axioms BeyondImp038PersistentOr.desc_spec
#print axioms BeyondImp038PersistentOr.descAll_le
#print axioms BeyondImp038PersistentOr.internD_spec
#print axioms BeyondImp038PersistentOr.internCol_spec
#print axioms BeyondImp038PersistentOr.internSeq_spec
#print axioms BeyondImp038PersistentOr.example_run
