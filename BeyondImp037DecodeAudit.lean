module

public import BeyondImp037LevelAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Decode

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath BeyondImp037PairRank
  BeyondImp037Level

section Prelim

@[expose] public def ArenaOk37 {w : ℕ} (m : Mem w) (DIR : ℕ) (R : ℕ → List (ℕ × ℕ)) (H : ℕ) :
    Prop :=
  ∀ h, h < H → ∃ LB RB : ℕ, Holds m (DIR + 2 * h) LB ∧ Holds m (DIR + 2 * h + 1) RB ∧
    ∀ c, c < (dictAt R H h).card →
      Holds m (LB + c) (unrk (dictAt R H h) c).1 ∧ Holds m (RB + c) (unrk (dictAt R H h) c).2

@[expose] public def ArenaIn37 {w : ℕ} (m : Mem w) (DIR : ℕ) (R : ℕ → List (ℕ × ℕ))
    (H alo ahi : ℕ) : Prop :=
  alo ≤ DIR ∧ DIR + 2 * H ≤ ahi ∧
  ∀ h, h < H → ∃ LB RB : ℕ, Holds m (DIR + 2 * h) LB ∧ Holds m (DIR + 2 * h + 1) RB ∧
    alo ≤ LB ∧ LB + (dictAt R H h).card ≤ ahi ∧ alo ≤ RB ∧ RB + (dictAt R H h).card ≤ ahi ∧
    ∀ c, c < (dictAt R H h).card →
      Holds m (LB + c) (unrk (dictAt R H h) c).1 ∧ Holds m (RB + c) (unrk (dictAt R H h) c).2

public theorem ArenaIn37.toOk {w DIR H alo ahi : ℕ} {R : ℕ → List (ℕ × ℕ)} {m : Mem w}
    (hA : ArenaIn37 m DIR R H alo ahi) : ArenaOk37 m DIR R H := fun h hh ↦ by
  obtain ⟨LB, RB, a, b, -, -, -, -, e⟩ := hA.2.2 h hh
  exact ⟨LB, RB, a, b, e⟩

public theorem ArenaIn37.of_same {w DIR H alo ahi : ℕ} {R : ℕ → List (ℕ × ℕ)} {m m' : Mem w}
    (hA : ArenaIn37 m DIR R H alo ahi) (s : Same alo ahi m m') (fit : ahi ≤ 2 ^ w) :
    ArenaIn37 m' DIR R H alo ahi := by
  obtain ⟨d1, d2, hh⟩ := hA
  refine ⟨d1, d2, fun h hH ↦ ?_⟩
  obtain ⟨LB, RB, e1, e2, l1, l2, l3, l4, ent⟩ := hh h hH
  refine ⟨LB, RB, e1.of_same s (by omega) (by omega) (by omega),
    e2.of_same s (by omega) (by omega) (by omega), l1, l2, l3, l4, fun c hc ↦ ?_⟩
  obtain ⟨x, y⟩ := ent c hc
  exact ⟨x.of_same s (by omega) (by omega) (by omega), y.of_same s (by omega) (by omega) (by omega)⟩

public theorem cid_lt_card (R : ℕ → List (ℕ × ℕ)) (H h : ℕ) {k : ℕ} (hk : k < 2 ^ (H - (h + 1)))
    (c : Option ℕ) : cid R H (h + 1) k c < (dictAt R H h).card := by
  rw [cid_succ]
  exact rnk_lt_card (cid_pair_mem R H h hk c)

public theorem cid_zero_le_one {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) (H k : ℕ)
    (c : Option ℕ) : cid R H 0 k c ≤ 1 := by
  rw [cid_zero hR]
  cases cbit R k c <;> simp

public theorem child_lt37 {H h k : ℕ} (hh : h + 1 ≤ H) (hk : k < 2 ^ (H - (h + 1))) :
    2 * k + 1 < 2 ^ (H - h) := by
  have : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
    rw [← pow_succ']; congr 1; omega
  omega

public theorem cid_lt_word {w DIR H alo ahi : ℕ} {R : ℕ → List (ℕ × ℕ)} {m : Mem w}
    (hR : ∀ i, CanonicalRuns (R i)) (hA : ArenaIn37 m DIR R H alo ahi) (fit : ahi < 2 ^ w)
    (two : 2 ≤ 2 ^ w) {h k : ℕ} (hh : h ≤ H) (hk : k < 2 ^ (H - h)) (c : Option ℕ) :
    cid R H h k c < 2 ^ w := by
  cases h with
  | zero => have := cid_zero_le_one hR H k c; omega
  | succ g =>
    obtain ⟨LB, RB, -, -, -, l2, -, -, -⟩ := hA.2.2 g (by omega)
    have := cid_lt_card R H g hk c
    omega

public theorem beq_ofNat37 {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a == BitVec.ofNat w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have ne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [h, ne]

section ops
variable {w : ℕ} {m : Mem w}

public theorem eqCells37_spec {dst aSlot bSlot a b : ℕ} (aCell : Holds m aSlot a)
    (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .eq dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (if a = b then 1 else 0)))) :=
  order74OpCells_spec aCell bCell
    (by simp only [evalWordBinary, comparisonWord, beq_ofNat37 ha hb, decide_eq_true_eq])
    aFits bFits dstFits

end ops

@[expose] public def FrameD37 {w : ℕ} (c S sl X Y len : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → c ≤ i → (i < S ∨ S + sl ≤ i) → (i < X ∨ X + len ≤ i) →
    (i < Y ∨ Y + len ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem FrameD37.refl {w : ℕ} (c S sl X Y len : ℕ) (m : Mem w) :
    FrameD37 c S sl X Y len m m := fun _ _ _ _ _ _ ↦ rfl

public theorem FrameD37.trans {w c S sl X Y len : ℕ} {m₁ m₂ m₃ : Mem w}
    (h₁ : FrameD37 c S sl X Y len m₁ m₂) (h₂ : FrameD37 c S sl X Y len m₂ m₃) :
    FrameD37 c S sl X Y len m₁ m₃ :=
  fun i fi ci s x y ↦ (h₂ i fi ci s x y).trans (h₁ i fi ci s x y)

public theorem FrameD37.update {w c S sl X Y len a : ℕ} {m m' : Mem w} {v : Value w}
    (h : FrameD37 c S sl X Y len m m') (fa : a < 2 ^ w)
    (ha : a < c ∨ (S ≤ a ∧ a < S + sl) ∨ (X ≤ a ∧ a < X + len) ∨ (Y ≤ a ∧ a < Y + len)) :
    FrameD37 c S sl X Y len m (cellUpdate m' a v) :=
  fun i fi ci s x y ↦ (cellUpdate_other m' v fi fa (by omega)).trans (h i fi ci s x y)

public theorem FrameD37.keeps {w c S sl X Y len lo hi : ℕ} {m m' m'' : Mem w}
    (h : FrameD37 c S sl X Y len m m') (k : Keeps 0 lo hi m' m'') (hc : hi ≤ c) :
    FrameD37 c S sl X Y len m m'' :=
  fun i fi ci s x y ↦ (k i fi (Nat.zero_le _) (by omega)).trans (h i fi ci s x y)

syntax "hread" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| hread) => `(tactic| cell_read [Holds])
  | `(tactic| hread [$ls,*]) => `(tactic| cell_read [Holds, $ls,*])

public theorem Holds.keeps {w a v lo hi : ℕ} {m m' : Mem w} (h : Holds m a v)
    (k : Keeps 0 lo hi m m') (fa : a < 2 ^ w) (wa : a < lo ∨ hi ≤ a) : Holds m' a v :=
  (k.read fa (Nat.zero_le _) wa).trans h

macro "framed_chain" : tactic => `(tactic| (repeat (first
  | exact FrameD37.refl _ _ _ _ _ _ _
  | assumption
  | refine FrameD37.update ?_ (by omega) (by omega))))

public theorem Stream37.snoc {w T I : ℕ} {m m' : Mem w} {s : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (h : Stream37 m T I s)
    (keep : ∀ j, j < s.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (I + j)) = m (BitVec.ofNat w (I + j)))
    (nT : Holds m' (T + s.length) x.1) (nI : Holds m' (I + s.length) x.2) :
    Stream37 m' T I (s ++ [x]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < s.length
  · obtain ⟨k1, k2⟩ := keep j hlt
    obtain ⟨o1, o2⟩ := h j hlt
    rw [List.getElem_append_left hlt]
    exact ⟨k1.trans o1, k2.trans o2⟩
  · have e : j = s.length := by omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨nT, nI⟩

public theorem Stream37.congr {w T I : ℕ} {m m' : Mem w} {s : List (ℕ × ℕ)}
    (h : Stream37 m T I s)
    (keep : ∀ j, j < s.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (I + j)) = m (BitVec.ofNat w (I + j))) : Stream37 m' T I s := by
  intro j hj
  obtain ⟨k1, k2⟩ := keep j hj
  obtain ⟨o1, o2⟩ := h j hj
  exact ⟨k1.trans o1, k2.trans o2⟩

end Prelim

section Descend

public structure DRec where
  h : ℕ
  k : ℕ
  c : Option ℕ
  c' : Option ℕ

@[expose] public noncomputable def dDesc (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (r : DRec) : List ℕ :=
  descend R H r.h r.k (cid R H r.h r.k r.c) (cid R H r.h r.k r.c')

@[expose] public noncomputable def dVis (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (r : DRec) : ℕ :=
  visits R H r.h r.k (cid R H r.h r.k r.c) (cid R H r.h r.k r.c')

public theorem visits_pos (R : ℕ → List (ℕ × ℕ)) (H : ℕ) :
    ∀ h k a b, 1 ≤ visits R H h k a b
  | 0, _, _, _ => by simp [visits]
  | h + 1, k, a, b => by
    rw [visits]; split_ifs <;> omega

@[expose] public def DStack37 {w : ℕ} (m : Mem w) (R : ℕ → List (ℕ × ℕ)) (H S : ℕ)
    (st : List DRec) : Prop :=
  ∀ i (hi : i < st.length), Holds m (S + 4 * i) st[i].h ∧ Holds m (S + 4 * i + 1) st[i].k ∧
    Holds m (S + 4 * i + 2) (cid R H st[i].h st[i].k st[i].c) ∧
    Holds m (S + 4 * i + 3) (cid R H st[i].h st[i].k st[i].c')

public theorem DStack37.pop {w S H : ℕ} {R : ℕ → List (ℕ × ℕ)} {m : Mem w} {st : List DRec}
    {r : DRec} (h : DStack37 m R H S (st ++ [r])) :
    DStack37 m R H S st ∧ Holds m (S + 4 * st.length) r.h ∧
      Holds m (S + 4 * st.length + 1) r.k ∧
      Holds m (S + 4 * st.length + 2) (cid R H r.h r.k r.c) ∧
      Holds m (S + 4 * st.length + 3) (cid R H r.h r.k r.c') := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · have := h st.length (by simp)
    simpa using this

public theorem DStack37.push {w S H : ℕ} {R : ℕ → List (ℕ × ℕ)} {m m' : Mem w} {st : List DRec}
    {r : DRec} (h : DStack37 m R H S st)
    (keep : ∀ i, i < st.length → ∀ q, q < 4 →
      m' (BitVec.ofNat w (S + 4 * i + q)) = m (BitVec.ofNat w (S + 4 * i + q)))
    (n0 : Holds m' (S + 4 * st.length) r.h) (n1 : Holds m' (S + 4 * st.length + 1) r.k)
    (n2 : Holds m' (S + 4 * st.length + 2) (cid R H r.h r.k r.c))
    (n3 : Holds m' (S + 4 * st.length + 3) (cid R H r.h r.k r.c')) :
    DStack37 m' R H S (st ++ [r]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < st.length
  · obtain ⟨o0, o1, o2, o3⟩ := h i hlt
    rw [List.getElem_append_left hlt]
    have k0 := keep i hlt 0 (by omega)
    rw [Nat.add_zero] at k0
    exact ⟨k0.trans o0, (keep i hlt 1 (by omega)).trans o1, (keep i hlt 2 (by omega)).trans o2,
      (keep i hlt 3 (by omega)).trans o3⟩
  · have e : i = st.length := by omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨n0, n1, n2, n3⟩

public theorem DStack37.congr {w S H : ℕ} {R : ℕ → List (ℕ × ℕ)} {m m' : Mem w} {st : List DRec}
    (h : DStack37 m R H S st)
    (keep : ∀ i, i < st.length → ∀ q, q < 4 →
      m' (BitVec.ofNat w (S + 4 * i + q)) = m (BitVec.ofNat w (S + 4 * i + q))) :
    DStack37 m' R H S st := by
  intro i hi
  obtain ⟨o0, o1, o2, o3⟩ := h i hi
  have k0 := keep i hi 0 (by omega)
  rw [Nat.add_zero] at k0
  exact ⟨k0.trans o0, (keep i hi 1 (by omega)).trans o1, (keep i hi 2 (by omega)).trans o2,
    (keep i hi 3 (by omega)).trans o3⟩

public theorem length_le_of_heights {l : List DRec} {lo H : ℕ}
    (hp : (l.map DRec.h).Pairwise (· > ·)) (hb : ∀ x ∈ l, lo ≤ x.h ∧ x.h ≤ H) (hlo : lo ≤ H + 1) :
    l.length + lo ≤ H + 1 := by
  have nd : (l.map DRec.h).Nodup := hp.imp fun h ↦ by omega
  have sub : l.map DRec.h ⊆ List.range' lo (H + 1 - lo) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := hb r hr
    rw [List.mem_range'_1]
    omega
  have := (List.subperm_of_subset nd sub).length_le
  simp only [List.length_map, List.length_range'] at this
  omega

@[expose] public def DShape (H : ℕ) (st : List DRec) : Prop :=
  st = [] ∨ ∃ base t, st = base ++ [t] ∧ (base.map DRec.h).Pairwise (· > ·) ∧
    (∀ x ∈ base, t.h ≤ x.h ∧ x.h ≤ H) ∧ t.h ≤ H

public theorem DShape.pop {H : ℕ} {st : List DRec} {r : DRec} (h : DShape H (st ++ [r])) :
    DShape H st ∧ (st.map DRec.h).Pairwise (· > ·) ∧ (∀ x ∈ st, r.h ≤ x.h ∧ x.h ≤ H) ∧
      r.h ≤ H := by
  rcases h with h | ⟨base, t, e, p, hb, ht⟩
  · simp at h
  obtain ⟨e1, e2⟩ := List.append_inj' e rfl
  obtain rfl : r = t := by simpa using e2
  subst e1
  refine ⟨?_, p, hb, ht⟩
  rcases List.eq_nil_or_concat' st with h0 | ⟨L, b, rfl⟩
  · exact Or.inl h0
  · right
    rw [List.map_append, List.pairwise_append] at p
    refine ⟨L, b, rfl, p.1, fun x hx ↦ ⟨?_, (hb x (by simp [hx])).2⟩, (hb b (by simp)).2⟩
    have := p.2.2 x.h (List.mem_map.mpr ⟨x, hx, rfl⟩) b.h (by simp)
    omega

public theorem DShape.push {H : ℕ} {st : List DRec} {r1 r2 : DRec} {g : ℕ}
    (hp : (st.map DRec.h).Pairwise (· > ·)) (hb : ∀ x ∈ st, g + 1 ≤ x.h ∧ x.h ≤ H)
    (hg : g + 1 ≤ H) (h1 : r1.h = g) (h2 : r2.h = g) : DShape H (st ++ [r1, r2]) := by
  right
  refine ⟨st ++ [r1], r2, by simp, ?_, ?_, by omega⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hp, by simp, fun a ha b hb' ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
    have := hb x hx
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hb x hx; omega
    · simp only [List.mem_singleton] at hx; subst hx; omega

public theorem DShape.length_le {H : ℕ} {st : List DRec} (h : DShape H st) :
    st.length ≤ H + 2 := by
  rcases h with h | ⟨base, t, rfl, p, hb, ht⟩
  · simp [h]
  · have := length_le_of_heights (lo := 0) p (fun x hx ↦ ⟨Nat.zero_le _, (hb x hx).2⟩) (by omega)
    simp; omega

@[expose] public def dsPop (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 1) (C + 1) 4)
  (.seq (subConstCell C C 1)
  (.seq (derefWordCell (C + 1) 0 (C + 7))
  (.seq (derefWordCell (C + 1) 1 (C + 8))
  (.seq (derefWordCell (C + 1) 2 (C + 9))
  (.seq (derefWordCell (C + 1) 3 (C + 10))
    (order74OpCells .eq (C + 11) (C + 9) (C + 10)))))))

@[expose] public def dsEmit (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 8) (C + 3) 0)
  (.seq (storeWordDeref (C + 5) (C + 4) 0)
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (addConstCell (C + 4) (C + 4) 1) (addConstCell (C + 6) (C + 6) 1))))

@[expose] public def dsRead1 (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 12) (C + 7) 1)
  (.seq (order74OpCells .add (C + 13) (C + 12) (C + 12))
  (.seq (order74OpCells .add (C + 13) (C + 2) (C + 13))
  (.seq (derefWordCell (C + 13) 0 (C + 14)) (derefWordCell (C + 13) 1 (C + 15)))))

@[expose] public def dsRead2 (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 16) (C + 14) (C + 9))
  (.seq (derefWordCell (C + 16) 0 (C + 17))
  (.seq (order74OpCells .add (C + 16) (C + 15) (C + 9))
  (.seq (derefWordCell (C + 16) 0 (C + 18))
  (.seq (order74OpCells .add (C + 16) (C + 14) (C + 10))
  (.seq (derefWordCell (C + 16) 0 (C + 19))
  (.seq (order74OpCells .add (C + 16) (C + 15) (C + 10))
  (.seq (derefWordCell (C + 16) 0 (C + 20))
  (.seq (order74OpCells .add (C + 21) (C + 8) (C + 8)) (addConstCell (C + 22) (C + 21) 1)))))))))

@[expose] public def dsPush (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 12) (C + 1) 0)
  (.seq (storeWordDeref (C + 22) (C + 1) 1)
  (.seq (storeWordDeref (C + 18) (C + 1) 2)
  (.seq (storeWordDeref (C + 20) (C + 1) 3)
  (.seq (storeWordDeref (C + 12) (C + 1) 4)
  (.seq (storeWordDeref (C + 21) (C + 1) 5)
  (.seq (storeWordDeref (C + 17) (C + 1) 6)
  (.seq (storeWordDeref (C + 19) (C + 1) 7)
  (.seq (addConstCell (C + 1) (C + 1) 8) (addConstCell C C 2)))))))))

@[expose] public def dsExpand (C : ℕ) : Stmt :=
  .seq (dsRead1 C) (.seq (dsRead2 C) (dsPush C))

@[expose] public def dsBody (C : ℕ) : Stmt :=
  .seq (dsPop C) (iteCell (C + 11) (iteCell (C + 7) (dsEmit C) (dsExpand C)) skipStmt)

@[expose] public def descend37 (C : ℕ) : Stmt := whileCell C (dsBody C)

variable {w : ℕ}

@[expose] public def DsCore (R : ℕ → List (ℕ × ℕ)) (H C S OR OB DIR j E : ℕ)
    (pre : List (ℕ × ℕ)) (m0 : Mem w) (st : List DRec) (out : List ℕ) (m : Mem w) : Prop :=
  st.length ≤ H + 2 ∧ pre.length + out.length ≤ E ∧
  Holds m C st.length ∧ Holds m (C + 1) (S + 4 * st.length) ∧ Holds m (C + 2) DIR ∧
  Holds m (C + 3) (OR + (pre.length + out.length)) ∧
  Holds m (C + 4) (OB + (pre.length + out.length)) ∧ Holds m (C + 5) j ∧
  Holds m (C + 6) (pre.length + out.length) ∧
  DStack37 m R H S st ∧ Stream37 m OR OB (pre ++ out.map fun i ↦ (i, j)) ∧
  FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m0 m ∧ Same 0 C m0 m ∧ Same (C + 23) (C + 32) m0 m

@[expose] public def DsLay (w C S OR OB E H alo ahi : ℕ) : Prop :=
  C + 32 ≤ S ∧ S + 4 * (H + 2) ≤ alo ∧ alo ≤ ahi ∧ ahi ≤ OR ∧ OR + E ≤ OB ∧ OB + E < 2 ^ w ∧
    2 ^ H ≤ 2 ^ w

@[expose] public def DsInv (R : ℕ → List (ℕ × ℕ)) (H C S OR OB DIR j E : ℕ)
    (pre : List (ℕ × ℕ)) (tot : List ℕ) (m0 : Mem w) (g : List DRec × List ℕ) (m : Mem w) :
    Prop :=
  g.2 ++ g.1.reverse.flatMap (dDesc R H) = tot ∧ DShape H g.1 ∧
  (∀ r ∈ g.1, r.h ≤ H ∧ r.k < 2 ^ (H - r.h)) ∧ DsCore R H C S OR OB DIR j E pre m0 g.1 g.2 m

public theorem DsLay.facts {C S OR OB E H alo ahi : ℕ} (lay : DsLay w C S OR OB E H alo ahi) :
    H < 2 ^ w ∧ 2 ≤ 2 ^ w := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay
  have := Nat.lt_two_pow_self (n := H)
  omega

public theorem DsCore.of_keeps {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi : ℕ}
    {pre : List (ℕ × ℕ)} {m0 m m' : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi)
    (h : DsCore R H C S OR OB DIR j E pre m0 st out m) (k : Keeps 0 (C + 7) (C + 23) m m') :
    DsCore R H C S OR OB DIR j E pre m0 st out m' := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay
  obtain ⟨b1, b2, c0, c1, c2, c3, c4, c5, c6, stk, str, fr, same, same2⟩ := h
  have rd (i : ℕ) (fi : i < 2 ^ w) (hi : i < C + 7 ∨ C + 23 ≤ i) :
      m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := k i fi (Nat.zero_le _) hi
  refine ⟨b1, b2, (rd _ (by omega) (by omega)).trans c0, (rd _ (by omega) (by omega)).trans c1,
    (rd _ (by omega) (by omega)).trans c2, (rd _ (by omega) (by omega)).trans c3,
    (rd _ (by omega) (by omega)).trans c4, (rd _ (by omega) (by omega)).trans c5,
    (rd _ (by omega) (by omega)).trans c6, ?_, ?_, fr.keeps k (by omega), ?_, ?_⟩
  · exact stk.congr fun i hi q hq ↦ rd _ (by omega) (by omega)
  · refine str.congr fun i hi ↦ ?_
    have hi' : i < pre.length + out.length := by simpa using hi
    exact ⟨rd _ (by omega) (by omega), rd _ (by omega) (by omega)⟩
  · intro i fi li ui
    exact (rd i fi (by omega)).trans (same i fi li ui)
  · intro i fi li ui
    exact (rd i fi (by omega)).trans (same2 i fi li ui)

public theorem DsCore.arena {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi : ℕ}
    {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi) (h : DsCore R H C S OR OB DIR j E pre m0 st out m)
    (hA : ArenaIn37 m0 DIR R H alo ahi) : ArenaIn37 m DIR R H alo ahi := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay
  refine hA.of_same (fun i fi li ui ↦ h.2.2.2.2.2.2.2.2.2.2.2.1 i fi (by omega) (by omega)
    (by omega) (by omega)) (by omega)

public theorem dsPop_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi : ℕ}
    {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ} {r : DRec}
    (lay : DsLay w C S OR OB E H alo ahi) (hR : ∀ i, CanonicalRuns (R i))
    (hA : ArenaIn37 m DIR R H alo ahi) (hr : r.h ≤ H ∧ r.k < 2 ^ (H - r.h))
    (core : DsCore R H C S OR OB DIR j E pre m0 (st ++ [r]) out m) :
    MemSpec (dsPop C) m fun c m' ↦ c = 47 ∧ DsCore R H C S OR OB DIR j E pre m0 st out m' ∧
      Holds m' (C + 7) r.h ∧ Holds m' (C + 8) r.k ∧ Holds m' (C + 9) (cid R H r.h r.k r.c) ∧
      Holds m' (C + 10) (cid R H r.h r.k r.c') ∧
      m' (BitVec.ofNat w (C + 11)) =
        some (.word (if cid R H r.h r.k r.c = cid R H r.h r.k r.c' then 1 else 0)) := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  obtain ⟨hHw, two⟩ := lay.facts
  obtain ⟨b1, b2, c0, c1, c2, c3, c4, c5, c6, stk, str, fr, same, same2⟩ := core
  obtain ⟨stk', r0, r1, r2, r3⟩ := stk.pop
  have hlen : (st ++ [r]).length = st.length + 1 := by simp
  rw [hlen] at c0 c1 b1
  have ha := cid_lt_word hR hA (by omega) two hr.1 hr.2 r.c
  have hb := cid_lt_word hR hA (by omega) two hr.1 hr.2 r.c'
  have e4 : S + 4 * (st.length + 1) - 4 = S + 4 * st.length := by omega
  unfold dsPop
  mstep subConstCell_spec (a := S + 4 * (st.length + 1)) (k := 4) c1
  mstep subConstCell_spec (a := st.length + 1) (k := 1) (by hread)
  mstep derefWordCell_spec (p := S + 4 * st.length) (off := 0) (by hread [e4])
    (by hread)
  mstep derefWordCell_spec (p := S + 4 * st.length) (off := 1) (by hread [e4])
    (by hread)
  mstep derefWordCell_spec (p := S + 4 * st.length) (off := 2) (by hread [e4])
    (by hread)
  mstep derefWordCell_spec (p := S + 4 * st.length) (off := 3) (by hread [e4])
    (by hread)
  mlast eqCells37_spec (a := cid R H r.h r.k r.c) (b := cid R H r.h r.k r.c') (by hread)
    (by hread) ha hb
  refine ⟨rfl, ⟨by omega, b2, by hread [Nat.add_sub_cancel], by hread [e4],
    by hread, by hread, by hread, by hread, by hread, ?_, ?_, ?_, ?_, ?_⟩,
    by hread, by hread, by hread, by hread, by hread⟩
  · exact stk'.congr fun i hi q hq ↦ by hread
  · refine str.congr fun i hi ↦ ?_
    have hi' : i < pre.length + out.length := by simpa using hi
    exact ⟨by hread, by hread⟩
  · framed_chain
  · same_chain
  · same_chain

public theorem dsSkip_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E : ℕ}
    {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (core : DsCore R H C S OR OB DIR j E pre m0 st out m) :
    MemSpec skipStmt m fun c m' ↦ c = 1 ∧ DsCore R H C S OR OB DIR j E pre m0 st out m' :=
  (skipStmt_spec m).mono fun _ _ h ↦ by obtain ⟨h1, h2⟩ := h; subst h1 h2; exact ⟨rfl, core⟩

public theorem dsEmit_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi k : ℕ}
    {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi) (room : pre.length + out.length + 1 ≤ E)
    (core : DsCore R H C S OR OB DIR j E pre m0 st out m) (kCell : Holds m (C + 8) k) :
    MemSpec (dsEmit C) m fun c m' ↦ c = 32 ∧
      DsCore R H C S OR OB DIR j E pre m0 st (out ++ [k]) m' := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  obtain ⟨b1, b2, c0, c1, c2, c3, c4, c5, c6, stk, str, fr, same, same2⟩ := core
  unfold dsEmit
  mstep storeWordDeref_spec (p := OR + (pre.length + out.length)) (off := 0) kCell c3
  mstep storeWordDeref_spec (p := OB + (pre.length + out.length)) (off := 0) (by hread)
    (by hread)
  mstep addConstCell_spec (by hread)
  mstep addConstCell_spec (by hread)
  mlast addConstCell_spec (by hread)
  have hl : pre.length + (out ++ [k]).length = pre.length + out.length + 1 := by simp; omega
  have hm : pre ++ (out ++ [k]).map (fun i ↦ (i, j)) = (pre ++ out.map fun i ↦ (i, j)) ++ [(k, j)] :=
    by simp
  have hl2 : (pre ++ out.map fun i ↦ (i, j)).length = pre.length + out.length := by simp
  refine ⟨rfl, ⟨b1, by omega, by hread, by hread, by hread, ?_, ?_, by hread, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hl]; hread [show OR + (pre.length + out.length + 1) = OR + (pre.length + out.length) + 1
      by omega]
  · rw [hl]; hread [show OB + (pre.length + out.length + 1) = OB + (pre.length + out.length) + 1
      by omega]
  · rw [hl]; hread
  · exact stk.congr fun i hi q hq ↦ by hread
  · rw [hm]
    refine Stream37.snoc str (fun i hi ↦ ?_) ?_ ?_
    · rw [hl2] at hi
      exact ⟨by hread, by hread⟩
    · rw [hl2]; hread
    · rw [hl2]; hread
  · framed_chain
  · same_chain
  · same_chain

public theorem dsRead1_spec {C DIR g LB RB : ℕ} {m : Mem w} (hC : C + 32 < 2 ^ w)
    (dirLo : C + 32 ≤ DIR) (dirHi : DIR + 2 * g + 1 < 2 ^ w)
    (hCell : Holds m (C + 7) (g + 1)) (dCell : Holds m (C + 2) DIR)
    (hLB : Holds m (DIR + 2 * g) LB) (hRB : Holds m (DIR + 2 * g + 1) RB) :
    MemSpec (dsRead1 C) m fun cost m' ↦ cost = 34 ∧ Keeps 0 (C + 12) (C + 16) m m' ∧
      Holds m' (C + 12) g ∧ Holds m' (C + 14) LB ∧ Holds m' (C + 15) RB := by
  have eD : DIR + (g + g) = DIR + 2 * g := by ring
  unfold dsRead1
  mstep subConstCell_spec (a := g + 1) (k := 1) hCell
  mstep order74AddCells_spec (a := g) (b := g) (by hread [Nat.add_sub_cancel])
    (by hread [Nat.add_sub_cancel])
  mstep order74AddCells_spec (a := DIR) (b := g + g) (by hread) (by hread)
  mstep derefWordCell_spec (p := DIR + (g + g)) (off := 0) (by hread) (by hread [eD])
  mlast derefWordCell_spec (p := DIR + (g + g)) (off := 1) (by hread) (by hread [eD])
  exact ⟨rfl, by keeps_chain, by hread [Nat.add_sub_cancel], by hread, by hread⟩

public theorem dsRead2_spec {C LB RB A B k aL aR bL bR : ℕ} {m : Mem w} (hC : C + 32 < 2 ^ w)
    (lbLo : C + 32 ≤ LB) (rbLo : C + 32 ≤ RB) (f1 : LB + A < 2 ^ w) (f2 : RB + A < 2 ^ w)
    (f3 : LB + B < 2 ^ w) (f4 : RB + B < 2 ^ w)
    (lbCell : Holds m (C + 14) LB) (rbCell : Holds m (C + 15) RB) (aCell : Holds m (C + 9) A)
    (bCell : Holds m (C + 10) B) (kCell : Holds m (C + 8) k)
    (eaL : Holds m (LB + A) aL) (eaR : Holds m (RB + A) aR) (ebL : Holds m (LB + B) bL)
    (ebR : Holds m (RB + B) bR) :
    MemSpec (dsRead2 C) m fun cost m' ↦ cost = 69 ∧ Keeps 0 (C + 16) (C + 23) m m' ∧
      Holds m' (C + 17) aL ∧ Holds m' (C + 18) aR ∧ Holds m' (C + 19) bL ∧
      Holds m' (C + 20) bR ∧ Holds m' (C + 21) (2 * k) ∧ Holds m' (C + 22) (2 * k + 1) := by
  unfold dsRead2
  mstep order74AddCells_spec (a := LB) (b := A) lbCell aCell
  mstep derefWordCell_spec (p := LB + A) (off := 0) (by hread) (by hread)
  mstep order74AddCells_spec (a := RB) (b := A) (by hread) (by hread)
  mstep derefWordCell_spec (p := RB + A) (off := 0) (by hread) (by hread)
  mstep order74AddCells_spec (a := LB) (b := B) (by hread) (by hread)
  mstep derefWordCell_spec (p := LB + B) (off := 0) (by hread) (by hread)
  mstep order74AddCells_spec (a := RB) (b := B) (by hread) (by hread)
  mstep derefWordCell_spec (p := RB + B) (off := 0) (by hread) (by hread)
  mstep order74AddCells_spec (a := k) (b := k) (by hread) (by hread)
  mlast addConstCell_spec (a := k + k) (k := 1) (by hread)
  exact ⟨rfl, by keeps_chain, by hread, by hread, by hread, by hread,
    by hread [show k + k = 2 * k by ring], by hread [show k + k + 1 = 2 * k + 1 by ring]⟩

public theorem dsPush_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi g k : ℕ}
    {c c' : Option ℕ} {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi) (hst : st.length ≤ H)
    (core : DsCore R H C S OR OB DIR j E pre m0 st out m)
    (gCell : Holds m (C + 12) g) (k2 : Holds m (C + 21) (2 * k))
    (k21 : Holds m (C + 22) (2 * k + 1))
    (aL : Holds m (C + 17) (cid R H g (2 * k) c)) (aR : Holds m (C + 18) (cid R H g (2 * k + 1) c))
    (bL : Holds m (C + 19) (cid R H g (2 * k) c'))
    (bR : Holds m (C + 20) (cid R H g (2 * k + 1) c')) :
    MemSpec (dsPush C) m fun cost m' ↦ cost = 68 ∧
      DsCore R H C S OR OB DIR j E pre m0
        (st ++ [⟨g, 2 * k + 1, c, c'⟩, ⟨g, 2 * k, c, c'⟩]) out m' := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  obtain ⟨b1, b2, c0, c1, c2, c3, c4, c5, c6, stk, str, fr, same, same2⟩ := core
  unfold dsPush
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 0) gCell c1
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 1) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 2) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 3) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 4) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 5) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 6) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S + 4 * st.length) (off := 7) (by hread) (by hread)
  mstep addConstCell_spec (a := S + 4 * st.length) (k := 8) (by hread)
  mlast addConstCell_spec (a := st.length) (k := 2) (by hread)
  have hlen : (st ++ [(⟨g, 2 * k + 1, c, c'⟩ : DRec), ⟨g, 2 * k, c, c'⟩]).length =
      st.length + 2 := by simp
  refine ⟨rfl, ⟨by omega, b2, ?_, ?_, by hread, by hread, by hread, by hread,
    by hread, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hlen]; hread
  · rw [hlen]; hread [show S + 4 * (st.length + 2) = S + 4 * st.length + 8 by ring]
  · rw [show st ++ [(⟨g, 2 * k + 1, c, c'⟩ : DRec), ⟨g, 2 * k, c, c'⟩] =
      (st ++ [⟨g, 2 * k + 1, c, c'⟩]) ++ [⟨g, 2 * k, c, c'⟩] by simp]
    refine (stk.push (fun i hi q hq ↦ by hread) (by hread) (by hread) (by hread)
      (by hread)).push (fun _ _ _ _ ↦ rfl) ?_ ?_ ?_ ?_ <;>
      simp only [List.length_append, List.length_singleton] <;>
      hread [show S + 4 * (st.length + 1) = S + 4 * st.length + 4 by ring]
  · refine str.congr fun i hi ↦ ?_
    have hi' : i < pre.length + out.length := by simpa using hi
    exact ⟨by hread, by hread⟩
  · framed_chain
  · same_chain
  · same_chain

public theorem dsExpand_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi g k : ℕ}
    {c c' : Option ℕ} {pre : List (ℕ × ℕ)} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi) (hA : ArenaIn37 m DIR R H alo ahi)
    (hp : (st.map DRec.h).Pairwise (· > ·)) (hb : ∀ x ∈ st, g + 1 ≤ x.h ∧ x.h ≤ H)
    (hg : g + 1 ≤ H) (hk : k < 2 ^ (H - (g + 1)))
    (core : DsCore R H C S OR OB DIR j E pre m0 st out m)
    (hCell : Holds m (C + 7) (g + 1)) (kCell : Holds m (C + 8) k)
    (aCell : Holds m (C + 9) (cid R H (g + 1) k c))
    (bCell : Holds m (C + 10) (cid R H (g + 1) k c')) :
    MemSpec (dsExpand C) m fun cost m' ↦ cost = 171 ∧
      DsCore R H C S OR OB DIR j E pre m0
        (st ++ [⟨g, 2 * k + 1, c, c'⟩, ⟨g, 2 * k, c, c'⟩]) out m' := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  have hst := length_le_of_heights hp hb (by omega)
  obtain ⟨d1, d2, hh⟩ := hA
  obtain ⟨LB, RB, hLB, hRB, la1, la2, la3, la4, ent⟩ := hh g (by omega)
  have ha := cid_lt_card R H g hk c
  have hb' := cid_lt_card R H g hk c'
  obtain ⟨eaL, eaR⟩ := ent _ ha
  obtain ⟨ebL, ebR⟩ := ent _ hb'
  simp only [unrk_cid R H g hk] at eaL eaR ebL ebR
  have c2 : Holds m (C + 2) DIR := core.2.2.2.2.1
  unfold dsExpand
  refine MemSpec.bind (dsRead1_spec (by omega) (by omega) (by omega) hCell c2 hLB hRB) ?_
  rintro c1 m1 ⟨rfl, k1, g1, lb1, rb1⟩
  refine MemSpec.bind (dsRead2_spec (LB := LB) (RB := RB) (A := cid R H (g + 1) k c)
    (B := cid R H (g + 1) k c') (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) lb1 rb1 (Holds.keeps aCell k1 (by omega) (by omega))
    (Holds.keeps bCell k1 (by omega) (by omega)) (Holds.keeps kCell k1 (by omega) (by omega))
    (Holds.keeps eaL k1 (by omega) (by omega)) (Holds.keeps eaR k1 (by omega) (by omega))
    (Holds.keeps ebL k1 (by omega) (by omega)) (Holds.keeps ebR k1 (by omega) (by omega))) ?_
  rintro c2 m2 ⟨rfl, k2, x1, x2, x3, x4, x5, x6⟩
  have kk : Keeps 0 (C + 7) (C + 23) m m2 :=
    (k1.mono le_rfl (by omega) (by omega)).trans (k2.mono le_rfl (by omega) (by omega))
  refine MemSpec.mono (dsPush_spec lay (by omega) (core.of_keeps lay kk)
    (Holds.keeps g1 k2 (by omega) (by omega)) x5 x6 x1 x2 x3 x4) ?_
  rintro c3 m3 ⟨rfl, core3⟩
  exact ⟨rfl, core3⟩

public theorem dsBody_step {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi : ℕ}
    {pre : List (ℕ × ℕ)} {tot : List ℕ} {m0 m : Mem w} {st : List DRec} {out : List ℕ}
    (lay : DsLay w C S OR OB E H alo ahi) (hR : ∀ i, CanonicalRuns (R i))
    (arena : ArenaIn37 m0 DIR R H alo ahi) (hE : pre.length + tot.length ≤ E)
    (hI : DsInv R H C S OR OB DIR j E pre tot m0 (st, out) m) (hne : st ≠ []) :
    MemSpec (dsBody C) m fun cost m' ↦ ∃ g', DsInv R H C S OR OB DIR j E pre tot m0 g' m' ∧
      (g'.1.map (dVis R H)).sum < (st.map (dVis R H)).sum ∧
      cost + 4 + 240 * (g'.1.map (dVis R H)).sum ≤ 240 * (st.map (dVis R H)).sum := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  obtain ⟨hHw, two⟩ := lay.facts
  obtain ⟨heq, shape, valid, core⟩ := hI
  obtain ⟨st', r, rfl⟩ : ∃ st' r, st = st' ++ [r] := by
    rcases List.eq_nil_or_concat' st with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨shp', pw, hb, hrH⟩ := shape.pop
  have hr := valid r (by simp)
  have hA : ArenaIn37 m DIR R H alo ahi := core.arena lay arena
  have heq' : out ++ dDesc R H r ++ st'.reverse.flatMap (dDesc R H) = tot := by
    rw [← heq]; simp
  have hsum : ((st' ++ [r]).map (dVis R H)).sum = (st'.map (dVis R H)).sum + dVis R H r := by
    simp
  have valid' : ∀ x ∈ st', x.h ≤ H ∧ x.k < 2 ^ (H - x.h) := fun x hx ↦ valid x (by simp [hx])
  unfold dsBody
  refine MemSpec.bind (dsPop_spec lay hR hA hr core) ?_
  rintro c1 m1 ⟨rfl, core1, e7, e8, e9, e10, e11⟩
  rw [hsum]
  obtain ⟨h, k, c, c'⟩ := r
  simp only at e7 e8 e9 e10 e11 hr hb hrH
  by_cases hab : cid R H h k c = cid R H h k c'
  · simp only [hab, ↓reduceIte] at e11
    refine MemSpec.iteCell_nonzero e11 (one_ne_zero_word (by omega)) ?_ (by omega)
    refine MemSpec.mono (dsSkip_spec core1) ?_
    rintro c2 m2 ⟨rfl, core2⟩
    have hd : dDesc R H ⟨h, k, c, c'⟩ = [] := by cases h <;> simp [dDesc, descend, hab]
    have hv : dVis R H ⟨h, k, c, c'⟩ = 1 := by cases h <;> simp [dVis, visits, hab]
    refine ⟨(st', out), ⟨?_, shp', valid', core2⟩, ?_, ?_⟩
    · rw [hd] at heq'; simpa using heq'
    · dsimp only; rw [hv]; omega
    · dsimp only; rw [hv]; omega
  · simp only [hab, ↓reduceIte] at e11
    refine MemSpec.iteCell_zero e11 ?_ (by omega)
    cases h with
    | zero =>
      refine MemSpec.iteCell_zero (by rw [e7]; rfl) ?_ (by omega)
      have hd : dDesc R H ⟨0, k, c, c'⟩ = [k] := by simp [dDesc, descend, hab]
      have hv : dVis R H ⟨0, k, c, c'⟩ = 1 := by simp [dVis, visits]
      rw [hd] at heq'
      have room : pre.length + out.length + 1 ≤ E := by
        have := congrArg List.length heq'
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine MemSpec.mono (dsEmit_spec lay room core1 e8) ?_
      rintro c2 m2 ⟨rfl, core2⟩
      refine ⟨(st', out ++ [k]), ⟨?_, shp', valid', core2⟩, ?_, ?_⟩
      · simpa using heq'
      · dsimp only; rw [hv]; omega
      · dsimp only; rw [hv]; omega
    | succ g =>
      refine MemSpec.iteCell_nonzero e7 (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      have hk : k < 2 ^ (H - (g + 1)) := hr.2
      refine MemSpec.mono (dsExpand_spec lay (core1.arena lay arena) pw hb hrH hk core1 e7 e8
        e9 e10) ?_
      rintro c2 m2 ⟨rfl, core2⟩
      have hd : dDesc R H ⟨g + 1, k, c, c'⟩ =
          dDesc R H ⟨g, 2 * k, c, c'⟩ ++ dDesc R H ⟨g, 2 * k + 1, c, c'⟩ := by
        simp only [dDesc, descend, hab, ↓reduceIte, unrk_cid R H g hk]
      have hv : dVis R H ⟨g + 1, k, c, c'⟩ =
          1 + dVis R H ⟨g, 2 * k, c, c'⟩ + dVis R H ⟨g, 2 * k + 1, c, c'⟩ := by
        simp only [dVis, visits, hab, ↓reduceIte, unrk_cid R H g hk]
      have hc := child_lt37 hrH hk
      refine ⟨(st' ++ [⟨g, 2 * k + 1, c, c'⟩, ⟨g, 2 * k, c, c'⟩], out),
        ⟨?_, DShape.push pw hb hrH rfl rfl, ?_, core2⟩, ?_, ?_⟩
      · rw [← heq', hd]; simp
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with hx | rfl | rfl
        · exact valid' x hx
        · dsimp only; exact ⟨by omega, hc⟩
        · dsimp only; exact ⟨by omega, by omega⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil]
        rw [hv]; omega
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil]
        rw [hv]; omega

public theorem descend37_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR j E alo ahi : ℕ}
    {pre : List (ℕ × ℕ)} {m : Mem w} {r0 : DRec}
    (lay : DsLay w C S OR OB E H alo ahi) (hR : ∀ i, CanonicalRuns (R i))
    (arena : ArenaIn37 m DIR R H alo ahi) (hr0 : r0.h ≤ H ∧ r0.k < 2 ^ (H - r0.h))
    (hE : pre.length + (dDesc R H r0).length ≤ E)
    (core : DsCore R H C S OR OB DIR j E pre m [r0] [] m) :
    MemSpec (descend37 C) m fun cost m' ↦
      DsCore R H C S OR OB DIR j E pre m [] (dDesc R H r0) m' ∧
      cost ≤ 240 * dVis R H r0 + 3 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay'
  obtain ⟨hHw, two⟩ := lay.facts
  have start : DsInv R H C S OR OB DIR j E pre (dDesc R H r0) m ([r0], []) m := by
    refine ⟨by simp, Or.inr ⟨[], r0, rfl, by simp, by simp, hr0.1⟩, ?_, core⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hr0
  refine MemSpec.mono (MemSpec.whileCell (G := List DRec × List ℕ)
    (DsInv R H C S OR OB DIR j E pre (dDesc R H r0) m)
    (fun g ↦ (g.1.map (dVis R H)).sum) (fun g ↦ 240 * (g.1.map (dVis R H)).sum) (by omega)
    ?_ ?_ start) ?_
  · rintro g m' ⟨-, -, -, core'⟩
    exact ⟨_, core'.2.2.1⟩
  · rintro ⟨st, out⟩ m' v hI hv hz
    have hne : st ≠ [] := by
      rintro rfl
      rw [hI.2.2.2.2.2.1] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    exact dsBody_step lay hR arena hE hI hne
  · rintro cost m' ⟨⟨st, out⟩, ⟨heq, -, -, core'⟩, hz, hc⟩
    have hst : st = [] := by
      have b1 : st.length ≤ H + 2 := core'.1
      have c0 : Holds m' C st.length := core'.2.2.1
      rw [c0] at hz
      by_contra hne
      have hpos : 0 < st.length := List.length_pos_of_ne_nil hne
      exact ofNat_word_ne_zero hpos (by omega) (Value.word.inj (Option.some.inj hz))
    subst hst
    simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at heq
    subst heq
    refine ⟨core', ?_⟩
    simpa using hc

end Descend

section Diff

variable {w : ℕ}

public theorem FrameD37.arena {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR E alo ahi : ℕ}
    {m0 m : Mem w} (lay : DsLay w C S OR OB E H alo ahi)
    (fr : FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m0 m) (hA : ArenaIn37 m0 DIR R H alo ahi) :
    ArenaIn37 m DIR R H alo ahi := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay
  exact hA.of_same (fun i fi li ui ↦ fr i fi (by omega) (by omega) (by omega) (by omega))
    (by omega)

@[expose] public noncomputable def evPre (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (j : ℕ) :
    List (ℕ × ℕ) :=
  (List.range j).flatMap fun t ↦
    (descend R H H 0 (cid R H H 0 (tcol μ t)) (cid R H H 0 (tcol μ (t + 1)))).map fun i ↦ (i, t)

@[expose] public def rootRec (H : ℕ) (μ : List ℕ) (j : ℕ) : DRec := ⟨H, 0, tcol μ j, tcol μ (j + 1)⟩

public theorem evPre_full (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) :
    evPre R H μ (μ.length + 1) = targetEvents R H μ := rfl

public theorem evPre_succ (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (j : ℕ) :
    evPre R H μ (j + 1) = evPre R H μ j ++ (dDesc R H (rootRec H μ j)).map fun i ↦ (i, j) := by
  simp [evPre, List.range_succ, dDesc, rootRec]

public theorem evPre_length_mono (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) {j j' : ℕ}
    (h : j ≤ j') : (evPre R H μ j).length ≤ (evPre R H μ j').length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [evPre_succ, List.length_append]; omega

@[expose] public def dfSetup (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 25) 0 (C + 9))
  (.seq (derefWordCell (C + 25) 1 (C + 10))
  (.seq (storeWordDeref (C + 27) (C + 26) 0)
  (.seq (storeWordDeref (C + 23) (C + 26) 1)
  (.seq (storeWordDeref (C + 9) (C + 26) 2)
  (.seq (storeWordDeref (C + 10) (C + 26) 3)
  (.seq (addConstCell (C + 1) (C + 26) 4) (addConstCell C (C + 23) 1)))))))

@[expose] public def dfTail (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (addConstCell (C + 25) (C + 25) 1) (subConstCell (C + 24) (C + 24) 1))

@[expose] public def diff37 (C : ℕ) : Stmt :=
  whileCell (C + 24) (.seq (dfSetup C) (.seq (descend37 C) (dfTail C)))

@[expose] public def DfLay (w C RT S OR OB E H alo ahi N : ℕ) : Prop :=
  DsLay w C S OR OB E H alo ahi ∧ C + 32 ≤ RT ∧ RT + N + 2 ≤ S

@[expose] public def DfInv (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (C S OR OB DIR E RT : ℕ)
    (m0 : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ μ.length + 1 ∧ Holds m (C + 2) DIR ∧
  Holds m (C + 3) (OR + (evPre R H μ (μ.length + 1 - i)).length) ∧
  Holds m (C + 4) (OB + (evPre R H μ (μ.length + 1 - i)).length) ∧
  Holds m (C + 5) (μ.length + 1 - i) ∧ Holds m (C + 6) (evPre R H μ (μ.length + 1 - i)).length ∧
  Holds m (C + 23) 0 ∧ Holds m (C + 24) i ∧ Holds m (C + 25) (RT + (μ.length + 1 - i)) ∧
  Holds m (C + 26) S ∧ Holds m (C + 27) H ∧
  Stream37 m OR OB (evPre R H μ (μ.length + 1 - i)) ∧
  FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m0 m ∧ Same 0 C m0 m

public theorem dfSetup_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR E RT alo ahi j : ℕ}
    {μ : List ℕ} {pre : List (ℕ × ℕ)} {m0 m : Mem w}
    (lay : DfLay w C RT S OR OB E H alo ahi μ.length) (hj : j ≤ μ.length)
    (hE : pre.length ≤ E)
    (rt : ∀ t, t ≤ μ.length + 1 → Holds m0 (RT + t) (cid R H H 0 (tcol μ t)))
    (fr : FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m0 m) (same : Same 0 C m0 m)
    (c2 : Holds m (C + 2) DIR) (c3 : Holds m (C + 3) (OR + pre.length))
    (c4 : Holds m (C + 4) (OB + pre.length)) (c5 : Holds m (C + 5) j)
    (c6 : Holds m (C + 6) pre.length) (c23 : Holds m (C + 23) 0)
    (c25 : Holds m (C + 25) (RT + j)) (c26 : Holds m (C + 26) S) (c27 : Holds m (C + 27) H)
    (str : Stream37 m OR OB pre) :
    MemSpec (dfSetup C) m fun cost m' ↦ cost = 54 ∧
      DsCore R H C S OR OB DIR j E pre m' [rootRec H μ j] [] m' ∧
      FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 23) (C + 32) m m' := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, r1, r2⟩ := lay
  have e0 := rt j (by omega)
  have e1 := rt (j + 1) (by omega)
  have f0 : Holds m (RT + j) (cid R H H 0 (tcol μ j)) :=
    (fr (RT + j) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e0
  have f1 : Holds m (RT + j + 1) (cid R H H 0 (tcol μ (j + 1))) :=
    (fr (RT + j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (by rw [show RT + j + 1 = RT + (j + 1) by omega]; exact e1)
  unfold dfSetup
  mstep derefWordCell_spec (p := RT + j) (off := 0) c25 (by hread)
  mstep derefWordCell_spec (p := RT + j) (off := 1) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S) (off := 0) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S) (off := 1) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S) (off := 2) (by hread) (by hread)
  mstep storeWordDeref_spec (p := S) (off := 3) (by hread) (by hread)
  mstep addConstCell_spec (a := S) (k := 4) (by hread)
  mlast addConstCell_spec (a := 0) (k := 1) (by hread)
  refine ⟨rfl, ⟨by simp, by simp; omega, by hread, by hread, by hread, by simpa using (by hread),
    by simpa using (by hread), by hread, by simpa using (by hread), ?_, ?_,
    FrameD37.refl _ _ _ _ _ _ _, Same.refl _ _ _, Same.refl _ _ _⟩, ?_, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.getElem_singleton, rootRec, Nat.mul_zero, Nat.add_zero]
    exact ⟨by hread, by hread, by hread, by hread⟩
  · simp only [List.map_nil, List.append_nil]
    refine str.congr fun i hi ↦ ⟨by hread, by hread⟩
  · framed_chain
  · same_chain
  · intro i fi li ui
    hread

public theorem dfBody_step {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR E RT alo ahi i : ℕ}
    {μ : List ℕ} {m0 m : Mem w}
    (lay : DfLay w C RT S OR OB E H alo ahi μ.length) (hR : ∀ i, CanonicalRuns (R i))
    (arena : ArenaIn37 m0 DIR R H alo ahi) (hE : (targetEvents R H μ).length ≤ E)
    (rt : ∀ t, t ≤ μ.length + 1 → Holds m0 (RT + t) (cid R H H 0 (tcol μ t)))
    (hI : DfInv R H μ C S OR OB DIR E RT m0 (i + 1) m) :
    MemSpec (.seq (dfSetup C) (.seq (descend37 C) (dfTail C))) m fun cost m' ↦
      DfInv R H μ C S OR OB DIR E RT m0 i m' ∧
      cost ≤ 240 * dVis R H (rootRec H μ (μ.length + 1 - (i + 1))) + 75 := by
  have lay' := lay
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, r1, r2⟩ := lay'
  obtain ⟨hi, c2, c3, c4, c5, c6, c23, c24, c25, c26, c27, str, fr, same⟩ := hI
  generalize hjdef : μ.length + 1 - (i + 1) = j at *
  have hj : j ≤ μ.length := by omega
  have hj1 : μ.length + 1 - i = j + 1 := by omega
  have hEj : (evPre R H μ (j + 1)).length ≤ E :=
    (evPre_length_mono R H μ (by omega : j + 1 ≤ μ.length + 1)).trans
      (by rw [evPre_full]; exact hE)
  have hEj' : (evPre R H μ j).length + (dDesc R H (rootRec H μ j)).length ≤ E := by
    rw [evPre_succ, List.length_append, List.length_map] at hEj; exact hEj
  refine MemSpec.bind (dfSetup_spec lay hj (by omega) rt fr same c2 c3 c4 c5 c6 c23 c25 c26 c27
    str) ?_
  rintro c1 m1 ⟨rfl, core1, fr1, same1, s1⟩
  refine MemSpec.bind (descend37_spec lay.1 hR (fr1.arena lay.1 arena)
    ⟨le_rfl, by simp [rootRec]⟩ hEj' core1) ?_
  rintro c2' m2 ⟨core2, cost2⟩
  obtain ⟨b1, b2, d0, d1, d2, d3, d4, d5, d6, stk, str2, fr2, sm2, sm22⟩ := core2
  have t23 : Holds m2 (C + 23) 0 :=
    (c23.of_same s1 (by omega) (by omega) (by omega)).of_same sm22 (by omega) (by omega) (by omega)
  have t25 : Holds m2 (C + 25) (RT + j) :=
    (c25.of_same s1 (by omega) (by omega) (by omega)).of_same sm22 (by omega) (by omega) (by omega)
  have t24 : Holds m2 (C + 24) (i + 1) :=
    (c24.of_same s1 (by omega) (by omega) (by omega)).of_same sm22 (by omega) (by omega) (by omega)
  have t26 : Holds m2 (C + 26) S :=
    (c26.of_same s1 (by omega) (by omega) (by omega)).of_same sm22 (by omega) (by omega) (by omega)
  have t27 : Holds m2 (C + 27) H :=
    (c27.of_same s1 (by omega) (by omega) (by omega)).of_same sm22 (by omega) (by omega) (by omega)
  have frm := fr1.trans fr2
  have smm := same1.trans sm2
  have hlenS : (evPre R H μ (μ.length + 1 - i)).length =
      (evPre R H μ j).length + (dDesc R H (rootRec H μ j)).length := by
    rw [hj1, evPre_succ]; simp
  unfold dfTail
  mstep addConstCell_spec (a := j) (k := 1) (by hread)
  mstep addConstCell_spec (a := RT + j) (k := 1) (by hread)
  mlast subConstCell_spec (a := i + 1) (k := 1) (by hread)
  refine ⟨⟨by omega, by hread, ?_, ?_, ?_, ?_, by hread, by hread [Nat.add_sub_cancel], ?_,
    by hread, by hread, ?_, ?_, ?_⟩, by omega⟩
  · rw [hlenS]; hread
  · rw [hlenS]; hread
  · rw [hj1]; hread
  · rw [hlenS]; hread
  · rw [hj1]; hread [show RT + (j + 1) = RT + j + 1 by ring]
  · rw [hj1, evPre_succ]
    have hl : (evPre R H μ j ++ (dDesc R H (rootRec H μ j)).map fun i ↦ (i, j)).length ≤ E := by
      simp; omega
    exact str2.congr fun t ht ↦ ⟨by hread, by hread⟩
  · framed_chain
  · same_chain

public theorem diff37_spec {R : ℕ → List (ℕ × ℕ)} {H C S OR OB DIR E RT alo ahi : ℕ}
    {μ : List ℕ} {m : Mem w}
    (lay : DfLay w C RT S OR OB E H alo ahi μ.length) (hR : ∀ i, CanonicalRuns (R i))
    (arena : ArenaIn37 m DIR R H alo ahi) (hE : (targetEvents R H μ).length ≤ E)
    (rt : ∀ t, t ≤ μ.length + 1 → Holds m (RT + t) (cid R H H 0 (tcol μ t)))
    (c2 : Holds m (C + 2) DIR) (c3 : Holds m (C + 3) OR) (c4 : Holds m (C + 4) OB)
    (c5 : Holds m (C + 5) 0) (c6 : Holds m (C + 6) 0) (c23 : Holds m (C + 23) 0)
    (c24 : Holds m (C + 24) (μ.length + 1)) (c25 : Holds m (C + 25) RT)
    (c26 : Holds m (C + 26) S) (c27 : Holds m (C + 27) H) :
    MemSpec (diff37 C) m fun cost m' ↦
      Stream37 m' OR OB (targetEvents R H μ) ∧
      Holds m' (C + 6) (targetEvents R H μ).length ∧
      FrameD37 (C + 32) S (4 * (H + 2)) OR OB E m m' ∧ Same 0 C m m' ∧
      cost ≤ 240 * totalVisits R H μ + 79 * (μ.length + 1) + 3 := by
  have lay' := lay
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, r1, r2⟩ := lay'
  have start : DfInv R H μ C S OR OB DIR E RT m (μ.length + 1) m := by
    have e0 : μ.length + 1 - (μ.length + 1) = 0 := Nat.sub_self _
    have ev0 : evPre R H μ 0 = [] := by simp [evPre]
    refine ⟨le_rfl, c2, ?_, ?_, ?_, ?_, c23, c24, ?_, c26, c27, ?_,
      FrameD37.refl _ _ _ _ _ _ _, Same.refl _ _ _⟩ <;> rw [e0] <;> try rw [ev0]
    · simpa using c3
    · simpa using c4
    · exact c5
    · exact c6
    · simpa using c25
    · intro t ht; simp at ht
  refine MemSpec.mono (MemSpec.countdown (DfInv R H μ C S OR OB DIR E RT m)
    (fun i ↦ 240 * dVis R H (rootRec H μ (μ.length + 1 - (i + 1))) + 75) (by omega) ?_ ?_
    start) ?_
  · rintro i m' ⟨hi, -, -, -, -, -, -, h24, -⟩
    exact ⟨by omega, h24⟩
  · intro i m' hI
    exact dfBody_step lay hR arena hE rt hI
  · rintro cost m' ⟨⟨-, -, -, -, -, h6, -, -, -, -, -, hs, hf, hsm⟩, hc⟩
    simp only [Nat.sub_zero, evPre_full] at h6 hs
    refine ⟨hs, h6, hf, hsm, ?_⟩
    have hsum : ∑ i ∈ Finset.range (μ.length + 1),
        (240 * dVis R H (rootRec H μ (μ.length + 1 - (i + 1))) + 75 + 4) =
        240 * totalVisits R H μ + 79 * (μ.length + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hr := Finset.sum_range_reflect (fun t ↦ dVis R H (rootRec H μ t)) (μ.length + 1)
      have hc : ∑ i ∈ Finset.range (μ.length + 1), dVis R H (rootRec H μ (μ.length + 1 - (i + 1)))
          = ∑ i ∈ Finset.range (μ.length + 1), dVis R H (rootRec H μ (μ.length + 1 - 1 - i)) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 2; omega
      rw [hc, hr]
      unfold totalVisits
      simp only [dVis, rootRec]
      ring
    omega

public theorem diff37_cost {R : ℕ → List (ℕ × ℕ)} {mr H : ℕ} (hR : ∀ i, CanonicalRuns (R i))
    (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ H) (μ : List ℕ) {cost : ℕ}
    (hc : cost ≤ 240 * totalVisits R H μ + 79 * (μ.length + 1) + 3) :
    (targetEvents R H μ).length = 2 * Lt R mr μ ∧
      cost ≤ 319 * (μ.length + 1) + 960 * H * Lt R mr μ + 3 := by
  refine ⟨targetEvents_length hR hpad hm μ, ?_⟩
  have := totalVisits_le hR hpad hm μ
  nlinarith

public theorem an6_equal_roots (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (j : ℕ)
    (he : cid R H H 0 (tcol μ j) = cid R H H 0 (tcol μ (j + 1))) :
    dDesc R H (rootRec H μ j) = [] ∧ dVis R H (rootRec H μ j) = 1 := by
  simp only [dDesc, dVis, rootRec, he]
  cases H <;> simp [descend, visits]

end Diff

section RegroupMath

public theorem filter_eq_range_filter {α : Type} (d : α) (p : α → Bool) :
    ∀ l : List α, ((List.range l.length).filter fun t ↦ p (l.getD t d)).map (fun t ↦ l.getD t d) =
      l.filter p
  | [] => by simp
  | a :: l => by
    have ih := filter_eq_range_filter d p l
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.filter_cons]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD] at ih
    split <;> simp [List.map_map, Function.comp_def, ih]

@[expose] public def sortedEv (ev : List (ℕ × ℕ)) (mr : ℕ) : List (ℕ × ℕ) :=
  (List.range mr).flatMap fun i ↦ ev.filter fun e ↦ decide (e.1 = i)

public theorem stable_regroup {ev : List (ℕ × ℕ)} {mr : ℕ} (hev : ∀ e ∈ ev, e.1 < mr)
    {ord : List ℕ} (hord : IsStableOrder (fun t ↦ (ev.getD t (0, 0)).1) ev.length ord) :
    ord.map (fun t ↦ ev.getD t (0, 0)) = sortedEv ev mr := by
  set key : ℕ → ℕ := fun t ↦ (ev.getD t (0, 0)).1 with hkey
  set idx : List ℕ := (List.range mr).flatMap fun i ↦
    (List.range ev.length).filter fun t ↦ decide (key t = i) with hidx
  have keylt : ∀ t, t < ev.length → key t < mr := by
    intro t ht
    simp only [hkey, List.getD_eq_getElem _ _ ht]
    exact hev _ (List.getElem_mem ht)
  have nd : idx.Nodup := by
    rw [hidx, List.nodup_flatMap]
    refine ⟨fun i _ ↦ List.nodup_range.filter _, ?_⟩
    refine List.pairwise_lt_range.imp_of_mem fun {a b} _ _ hab ↦ ?_
    simp only [Function.onFun]
    intro x hx hy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    omega
  have hst : IsStableOrder key ev.length idx := by
    refine ⟨(List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun x ↦ ?_, ?_⟩
    · simp only [hidx, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨i, -, hx, -⟩; exact hx
      · intro hx; exact ⟨key x, keylt x hx, hx, rfl⟩
    · rw [hidx, List.pairwise_flatMap]
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · refine (List.pairwise_lt_range.filter _).imp_of_mem fun {a b} ha hb hab ↦ ?_
        simp only [List.mem_filter, decide_eq_true_eq] at ha hb
        exact Or.inr ⟨by rw [ha.2, hb.2], hab⟩
      · refine List.pairwise_lt_range.imp_of_mem fun {a b} _ _ hab ↦ ?_
        intro x hx y hy
        simp only [List.mem_filter, decide_eq_true_eq] at hx hy
        exact Or.inl (by rw [hx.2, hy.2]; exact hab)
  rw [IsStableOrder.unique hord hst, hidx, List.map_flatMap, sortedEv]
  congr 1
  funext i
  exact filter_eq_range_filter (0, 0) (fun e ↦ decide (e.1 = i)) ev

public theorem filter_row_eq (l : List (ℕ × ℕ)) (i : ℕ) :
    l.filter (fun e ↦ decide (e.1 = i)) =
      ((l.filter fun e ↦ decide (e.1 = i)).map Prod.snd).map fun b ↦ (i, b) := by
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (l.filter fun e ↦ decide (e.1 = i))]
  refine List.map_congr_left fun e he ↦ ?_
  have := (List.mem_filter.mp he).2
  simp only [decide_eq_true_eq] at this
  simp [← this]

public theorem sortedEv_target (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (mr : ℕ) :
    sortedEv (targetEvents R H μ) mr =
      (List.range mr).flatMap fun i ↦ (rowEvents R H μ i).map fun b ↦ (i, b) := by
  unfold sortedEv
  congr 1
  funext i
  rw [filter_row_eq]
  rfl

public theorem targetEvents_row_lt {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H mr : ℕ} (hpad : ∀ i, mr ≤ i → R i = []) (μ : List ℕ) :
    ∀ e ∈ targetEvents R H μ, e.1 < mr := by
  intro e he
  unfold targetEvents at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨j, hj, i, hi, rfl⟩ := he
  rw [descend_root hR, List.mem_filter, List.mem_range] at hi
  by_contra hge
  have hRi := hpad i (by omega)
  have : ∀ c, cbit R i c = false := by
    intro c; cases c with
    | none => rfl
    | some x => show inRuns (R i) x = false; rw [hRi]; rfl
  simp [this] at hi

public theorem pairUp_append : ∀ (a b : List ℕ), a.length % 2 = 0 →
    pairUp (a ++ b) = pairUp a ++ pairUp b
  | [], b, _ => by simp
  | [x], b, h => by simp at h
  | x :: y :: a, b, h => by
    simp only [List.cons_append, pairUp_cons_cons, List.cons.injEq, true_and]
    exact pairUp_append a b (by simp at h; omega)

public theorem pairUp_flatMap {f : ℕ → List ℕ} : ∀ L : List ℕ, (∀ i ∈ L, (f i).length % 2 = 0) →
    pairUp (L.flatMap f) = L.flatMap fun i ↦ pairUp (f i)
  | [], _ => by simp
  | i :: L, h => by
    rw [List.flatMap_cons, pairUp_append _ _ (h i (by simp)), List.flatMap_cons,
      pairUp_flatMap L fun x hx ↦ h x (by simp [hx])]

public theorem rowEvents_length {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {H i : ℕ}
    (hi : i < 2 ^ H) (μ : List ℕ) : (rowEvents R H μ i).length = 2 * rowRuns (bit R i) μ := by
  obtain ⟨hs, hm, -⟩ := targetRuns_exact hR hi μ
  have nd : (rowEvents R H μ i).Nodup := hs.imp fun h ↦ by omega
  rw [← List.toFinset_card_of_nodup nd, ← card_bd_listPos]
  congr 1
  ext x
  rw [List.mem_toFinset]
  exact hm x

public theorem pairUp_sortedEv {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H mr : ℕ} (hm : mr ≤ 2 ^ H) (μ : List ℕ) :
    pairUp ((sortedEv (targetEvents R H μ) mr).map Prod.snd) =
      ((List.range mr).map (targetRuns R H μ)).flatten := by
  rw [sortedEv_target, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_id']
  rw [pairUp_flatMap _ fun i hi ↦ by
    rw [rowEvents_length hR (by simp at hi; omega)]; omega]
  rw [List.flatMap_def]
  rfl

@[expose] public def keysBelow37 (ks : List ℕ) (i : ℕ) : ℕ := (ks.filter fun x ↦ decide (x < i)).length

public theorem flatten_getD_runsBefore (d : ℕ × ℕ) : ∀ (rows : List (List (ℕ × ℕ))) (i j : ℕ)
    (hi : i < rows.length) (hj : j < rows[i].length),
    rows.flatten.getD (runsBefore rows i + j) d = rows[i][j] ∧
      runsBefore rows i + j < runsBefore rows rows.length
  | [], i, j, hi, _ => absurd hi (by simp)
  | r :: rs, 0, j, _, hj => by
    simp only [List.getElem_cons_zero] at hj
    simp only [runsBefore_zero, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
      Option.getD_some, true_and]
    rw [runsBefore_length]; simp; omega
  | r :: rs, i + 1, j, hi, hj => by
    simp only [List.length_cons] at hi
    simp only [List.getElem_cons_succ] at hj ⊢
    obtain ⟨h1, h2⟩ := flatten_getD_runsBefore d rs i j (by omega) hj
    have e : ∀ k, runsBefore (r :: rs) (k + 1) = r.length + runsBefore rs k := fun k ↦ by
      simp [runsBefore]
    rw [List.length_cons, e, e]
    refine ⟨?_, by omega⟩
    rw [List.flatten_cons, List.getD_eq_getElem?_getD,
      show r.length + runsBefore rs i + j = r.length + (runsBefore rs i + j) by ring,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD,
      h1]

public theorem rowList74_of_flat {w Sout : ℕ} {m : Mem w} {rows : List (List (ℕ × ℕ))}
    (fit : Sout + rows.length + 1 + 3 * runsBefore rows rows.length < 2 ^ w)
    (vals : ∀ x ∈ rows.flatten, x.1 < 2 ^ w ∧ x.2 < 2 ^ w)
    (hdr : ∀ i, i ≤ rows.length → Holds m (Sout + i) (runsBefore rows i))
    (recs : ∀ s, s < runsBefore rows rows.length →
      Holds m (Sout + rows.length + 1 + 3 * s) (rows.flatten.getD s (0, 0)).1 ∧
      Holds m (Sout + rows.length + 1 + 3 * s + 1) (rows.flatten.getD s (0, 0)).2) :
    RowList74 m Sout rows := by
  refine ⟨le_rfl, fit, hdr, fun i hi ↦ runPairWords_iff.mpr fun j hj ↦ ?_⟩
  obtain ⟨e, lt⟩ := flatten_getD_runsBefore (0, 0) rows i j hi hj
  obtain ⟨r1, r2⟩ := recs _ lt
  rw [e] at r1 r2
  have hmem : rows[i][j] ∈ rows.flatten :=
    List.mem_flatten.mpr ⟨rows[i], List.getElem_mem hi, List.getElem_mem hj⟩
  obtain ⟨v1, v2⟩ := vals _ hmem
  refine ⟨v1, v2, ?_, ?_⟩
  · rw [show Sout + rows.length + 1 + 3 * runsBefore rows i + 3 * j =
      Sout + rows.length + 1 + 3 * (runsBefore rows i + j) by ring]; exact r1
  · rw [show Sout + rows.length + 1 + 3 * runsBefore rows i + 3 * j + 1 =
      Sout + rows.length + 1 + 3 * (runsBefore rows i + j) + 1 by ring]; exact r2

public theorem stable_keys_sorted {key : ℕ → ℕ} {K : ℕ} {ord : List ℕ}
    (h : IsStableOrder key K ord) : (ord.map key).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact h.2.imp fun hab ↦ by unfold StableBefore at hab; omega

@[expose] public noncomputable def tRows (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (mr : ℕ) :
    List (List (ℕ × ℕ)) :=
  (List.range mr).map (targetRuns R H μ)

public theorem keysBelow37_sortedEv {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H mr : ℕ} (hm : mr ≤ 2 ^ H) (μ : List ℕ) {i : ℕ} (hi : i ≤ mr) :
    keysBelow37 ((sortedEv (targetEvents R H μ) mr).map Prod.fst) i =
      2 * runsBefore (tRows R H μ mr) i := by
  have hlen : ∀ i', i' < mr → (rowEvents R H μ i').length = 2 * (targetRuns R H μ i').length := by
    intro i' hi'
    obtain ⟨-, -, -, -, -, e, -⟩ := targetRuns_exact hR (show i' < 2 ^ H by omega) μ
    rw [e, rowEvents_length hR (by omega)]
  have inner : ∀ a, ((((rowEvents R H μ a).map fun b ↦ (a, b)).map Prod.fst).filter
      fun x ↦ decide (x < i)).length = if a < i then (rowEvents R H μ a).length else 0 := by
    intro a
    rw [List.map_map]
    split_ifs with h
    · rw [List.filter_eq_self.mpr (fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        simpa using h)]
      simp
    · rw [List.filter_eq_nil_iff.mpr (fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        simpa using h)]
      simp
  unfold keysBelow37
  rw [sortedEv_target, List.map_flatMap, List.filter_flatMap, List.length_flatMap]
  simp only [inner]
  unfold runsBefore tRows
  rw [← List.map_take, List.take_range, Nat.min_eq_left hi]
  obtain ⟨d, rfl⟩ : ∃ d, mr = i + d := ⟨mr - i, by omega⟩
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  have h2 : ((List.range d).map ((fun a ↦ if a < i then (rowEvents R H μ a).length else 0) ∘
      (i + ·))).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    simp
  rw [h2, Nat.add_zero, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun a ha ↦ ?_
  have hai : a < i := List.mem_range.mp ha
  simp only [Function.comp_apply, hai, ↓reduceIte]
  exact hlen a (by omega)

public theorem pairUp_length : ∀ G : List ℕ, (pairUp G).length = G.length / 2
  | [] => rfl
  | [_] => by simp [pairUp]
  | a :: b :: G => by
    rw [pairUp_cons_cons, List.length_cons, pairUp_length G]
    simp only [List.length_cons]
    omega

public theorem pairUp_getD : ∀ (G : List ℕ) (s : ℕ), 2 * s + 1 < G.length →
    (pairUp G).getD s (0, 0) = (G.getD (2 * s) 0, G.getD (2 * s + 1) 0)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: G, 0, _ => by simp
  | a :: b :: G, s + 1, h => by
    have e1 : (a :: b :: G).getD (2 * (s + 1)) 0 = G.getD (2 * s) 0 := by
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, List.getD_cons_succ, List.getD_cons_succ]
    have e2 : (a :: b :: G).getD (2 * (s + 1) + 1) 0 = G.getD (2 * s + 1) 0 := by
      rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, List.getD_cons_succ,
        List.getD_cons_succ]
    rw [e1, e2, pairUp_cons_cons, List.getD_cons_succ]
    exact pairUp_getD G s (by simp at h; omega)

public theorem regroup_rowList {w : ℕ} {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H mr Sout : ℕ} (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ H) (μ : List ℕ)
    {ord : List ℕ} {m : Mem w}
    (hord : IsStableOrder (fun t ↦ ((targetEvents R H μ).getD t (0, 0)).1)
      (targetEvents R H μ).length ord)
    (fit : Sout + mr + 1 + 3 * Lt R mr μ < 2 ^ w) (bdFit : μ.length < 2 ^ w)
    (hdr : ∀ i, i ≤ mr → Holds m (Sout + i)
      (keysBelow37 (ord.map fun t ↦ ((targetEvents R H μ).getD t (0, 0)).1) i / 2))
    (recs : ∀ s, s < Lt R mr μ →
      Holds m (Sout + mr + 1 + 3 * s) ((targetEvents R H μ).getD (ord.getD (2 * s) 0) (0, 0)).2 ∧
      Holds m (Sout + mr + 1 + 3 * s + 1)
        ((targetEvents R H μ).getD (ord.getD (2 * s + 1) 0) (0, 0)).2) :
    RowList74 m Sout (tRows R H μ mr) := by
  set ev := targetEvents R H μ with hev
  have hreg := stable_regroup (targetEvents_row_lt hR hpad μ) hord
  have hlenT : (tRows R H μ mr).length = mr := by simp [tRows]
  have hks : (ord.map fun t ↦ (ev.getD t (0, 0)).1) = (sortedEv ev mr).map Prod.fst := by
    rw [← hreg, List.map_map]; rfl
  have hG : (sortedEv ev mr).map Prod.snd = ord.map fun t ↦ (ev.getD t (0, 0)).2 := by
    rw [← hreg, List.map_map]; rfl
  have hflat : (tRows R H μ mr).flatten = pairUp (ord.map fun t ↦ (ev.getD t (0, 0)).2) := by
    rw [← hG, hev, pairUp_sortedEv hR hm]; rfl
  have hordlen : ord.length = ev.length := hord.length
  have hevlen : ev.length = 2 * Lt R mr μ := targetEvents_length hR hpad hm μ
  have hrb : ∀ i, i ≤ mr → keysBelow37 (ord.map fun t ↦ (ev.getD t (0, 0)).1) i / 2 =
      runsBefore (tRows R H μ mr) i := by
    intro i hi
    rw [hks, keysBelow37_sortedEv hR hm μ hi]; omega
  have htot : runsBefore (tRows R H μ mr) mr = Lt R mr μ := by
    have h1 := hrb mr le_rfl
    have h2 : keysBelow37 (ord.map fun t ↦ (ev.getD t (0, 0)).1) mr = ev.length := by
      unfold keysBelow37
      rw [List.filter_eq_self.mpr, List.length_map, hordlen]
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have htl : t < ev.length := List.mem_range.mp (hord.1.mem_iff.mp ht)
      rw [List.getD_eq_getElem _ _ htl]
      simpa using targetEvents_row_lt hR hpad μ _ (List.getElem_mem htl)
    rw [h2, hevlen] at h1
    omega
  refine rowList74_of_flat (by rw [hlenT, htot]; exact fit) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨row, hrow, hx⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi' : i < 2 ^ H := by have := List.mem_range.mp hi; omega
    obtain ⟨-, -, -, hc, -, -, hstop⟩ := targetRuns_exact hR hi' μ
    have h2 := hstop x hx
    have h1 := hc.1 x hx
    omega
  · intro i hi
    rw [hlenT] at hi
    rw [← hrb i hi]; exact hdr i hi
  · intro s hs
    rw [hlenT] at hs ⊢
    rw [htot] at hs
    have hb : 2 * s + 1 < (ord.map fun t ↦ (ev.getD t (0, 0)).2).length := by
      simp only [List.length_map]; omega
    rw [hflat, pairUp_getD _ _ hb]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    have e0 : (2 * s) < ord.length := by omega
    have e1 : (2 * s + 1) < ord.length := by omega
    simp only [List.getElem?_eq_getElem e0, List.getElem?_eq_getElem e1, Option.map_some,
      Option.getD_some]
    obtain ⟨r1, r2⟩ := recs s hs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e0,
      List.getElem?_eq_getElem e1, Option.getD_some] at r1 r2
    exact ⟨r1, r2⟩

end RegroupMath

section RegroupMachine

variable {w : ℕ}

@[expose] public def rgPairBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 4))
  (.seq (order74OpCells .add (C + 5) (C + 2) (C + 4))
  (.seq (derefWordCell (C + 5) 0 (C + 6))
  (.seq (derefWordCell (C + 1) 1 (C + 7))
  (.seq (order74OpCells .add (C + 5) (C + 2) (C + 7))
  (.seq (derefWordCell (C + 5) 0 (C + 8))
  (.seq (storeWordDeref (C + 6) (C + 3) 0)
  (.seq (storeWordDeref (C + 8) (C + 3) 1)
  (.seq (addConstCell (C + 1) (C + 1) 2)
  (.seq (addConstCell (C + 3) (C + 3) 3) (subConstCell C C 1))))))))))

@[expose] public def rgPairs (C : ℕ) : Stmt := whileCell C (rgPairBody C)

@[expose] public def RpInv (C OUT OB W L : ℕ) (ord : List ℕ) (bdv : ℕ → ℕ) (m0 : Mem w) (i : ℕ)
    (m : Mem w) : Prop :=
  i ≤ L ∧ Holds m C i ∧ Holds m (C + 1) (OUT + 2 * (L - i)) ∧ Holds m (C + 2) OB ∧
  Holds m (C + 3) (W + 3 * (L - i)) ∧
  (∀ s, s < L - i → Holds m (W + 3 * s) (bdv (ord.getD (2 * s) 0)) ∧
    Holds m (W + 3 * s + 1) (bdv (ord.getD (2 * s + 1) 0))) ∧
  Keeps (C + 9) W (W + 3 * L) m0 m ∧ Same 0 C m0 m

@[expose] public def RpLay (w C OUT OB W L K : ℕ) : Prop :=
  C + 9 ≤ OUT ∧ C + 9 ≤ OB ∧ C + 9 ≤ W ∧ W + 3 * L < 2 ^ w ∧ OUT + 2 * L < 2 ^ w ∧
  OB + K < 2 ^ w ∧ (OUT + 2 * L ≤ W ∨ W + 3 * L ≤ OUT) ∧ (OB + K ≤ W ∨ W + 3 * L ≤ OB)

public theorem rgPairBody_step {C OUT OB W L K i : ℕ} {ord : List ℕ} {bdv : ℕ → ℕ}
    {m0 m : Mem w} (lay : RpLay w C OUT OB W L K)
    (ordIn : ∀ r, r < 2 * L → Holds m0 (OUT + r) (ord.getD r 0))
    (ordLt : ∀ r, r < 2 * L → ord.getD r 0 < K)
    (bdIn : ∀ q, q < K → Holds m0 (OB + q) (bdv q))
    (hI : RpInv C OUT OB W L ord bdv m0 (i + 1) m) :
    MemSpec (rgPairBody C) m fun cost m' ↦ RpInv C OUT OB W L ord bdv m0 i m' ∧ cost ≤ 74 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lay
  obtain ⟨hi, c0, c1, c2, c3, done, kp, same⟩ := hI
  generalize ht : L - (i + 1) = t at *
  have ht' : L - i = t + 1 := by omega
  have o0 := ordLt (2 * t) (by omega)
  have o1 := ordLt (2 * t + 1) (by omega)
  have rd0 : Holds m (OUT + 2 * t) (ord.getD (2 * t) 0) :=
    (kp.read (by omega) (by omega) (by omega)).trans (ordIn _ (by omega))
  have rd1 : Holds m (OUT + 2 * t + 1) (ord.getD (2 * t + 1) 0) :=
    (kp.read (by omega) (by omega) (by omega)).trans
      (by rw [show OUT + 2 * t + 1 = OUT + (2 * t + 1) by ring]; exact ordIn _ (by omega))
  have bd0 : Holds m (OB + ord.getD (2 * t) 0) (bdv (ord.getD (2 * t) 0)) :=
    (kp.read (by omega) (by omega) (by omega)).trans (bdIn _ o0)
  have bd1 : Holds m (OB + ord.getD (2 * t + 1) 0) (bdv (ord.getD (2 * t + 1) 0)) :=
    (kp.read (by omega) (by omega) (by omega)).trans (bdIn _ o1)
  generalize hx0 : ord.getD (2 * t) 0 = x0 at *
  generalize hx1 : ord.getD (2 * t + 1) 0 = x1 at *
  unfold rgPairBody
  mstep derefWordCell_spec (p := OUT + 2 * t) (off := 0) c1 (by hread)
  mstep order74AddCells_spec (a := OB) (b := x0) (by hread) (by hread)
  mstep derefWordCell_spec (p := OB + x0) (off := 0) (by hread) (by hread)
  mstep derefWordCell_spec (p := OUT + 2 * t) (off := 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := OB) (b := x1) (by hread) (by hread)
  mstep derefWordCell_spec (p := OB + x1) (off := 0) (by hread) (by hread)
  mstep storeWordDeref_spec (p := W + 3 * t) (off := 0) (by hread) (by hread)
  mstep storeWordDeref_spec (p := W + 3 * t) (off := 1) (by hread) (by hread)
  mstep addConstCell_spec (by hread)
  mstep addConstCell_spec (by hread)
  mlast subConstCell_spec (by hread)
  refine ⟨⟨by omega, by hread [Nat.add_sub_cancel], ?_, by hread, ?_, ?_, by keeps_chain,
    by same_chain⟩, by omega⟩
  · rw [ht']; hread [show OUT + 2 * (t + 1) = OUT + 2 * t + 2 by ring]
  · rw [ht']; hread [show W + 3 * (t + 1) = W + 3 * t + 3 by ring]
  · intro s hs
    rw [ht'] at hs
    by_cases hst : s < t
    · obtain ⟨d0, d1⟩ := done s hst
      exact ⟨by hread, by hread⟩
    · obtain rfl : s = t := by omega
      rw [hx0, hx1]
      exact ⟨by hread, by hread⟩

public theorem rgPairs_spec {C OUT OB W L K : ℕ} {ord : List ℕ} {bdv : ℕ → ℕ} {m : Mem w}
    (lay : RpLay w C OUT OB W L K)
    (ordIn : ∀ r, r < 2 * L → Holds m (OUT + r) (ord.getD r 0))
    (ordLt : ∀ r, r < 2 * L → ord.getD r 0 < K)
    (bdIn : ∀ q, q < K → Holds m (OB + q) (bdv q))
    (c0 : Holds m C L) (c1 : Holds m (C + 1) OUT) (c2 : Holds m (C + 2) OB)
    (c3 : Holds m (C + 3) W) :
    MemSpec (rgPairs C) m fun cost m' ↦
      (∀ s, s < L → Holds m' (W + 3 * s) (bdv (ord.getD (2 * s) 0)) ∧
        Holds m' (W + 3 * s + 1) (bdv (ord.getD (2 * s + 1) 0))) ∧
      Keeps (C + 9) W (W + 3 * L) m m' ∧ Same 0 C m m' ∧ cost ≤ 78 * L + 3 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lay'
  have start : RpInv C OUT OB W L ord bdv m L m := by
    refine ⟨le_rfl, c0, by simpa using c1, c2, by simpa using c3, fun s hs ↦ by omega,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  refine MemSpec.mono (MemSpec.countdown (RpInv C OUT OB W L ord bdv m) (fun _ ↦ 74)
    (by omega) ?_ (fun i m' hI ↦ rgPairBody_step lay ordIn ordLt bdIn hI) start) ?_
  · rintro i m' ⟨hi, h0, -⟩
    exact ⟨by omega, h0⟩
  · rintro cost m' ⟨⟨-, -, -, -, -, done, kp, same⟩, hc⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.sub_zero] at hc done
    exact ⟨done, kp, same, by omega⟩

public theorem keysBelow37_eq {ks : List ℕ} (hs : ks.Pairwise (· ≤ ·)) {i r : ℕ} (hr : r ≤ ks.length)
    (below : ∀ q, q < r → ks.getD q 0 < i) (stop : r = ks.length ∨ i ≤ ks.getD r 0) :
    keysBelow37 ks i = r := by
  unfold keysBelow37
  have hsplit : ks = ks.take r ++ ks.drop r := (List.take_append_drop r ks).symm
  rw [hsplit, List.filter_append]
  have h1 : (ks.take r).filter (fun x ↦ decide (x < i)) = ks.take r := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hq
    have := below q (by omega)
    rw [List.getElem_take, decide_eq_true_eq]
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have h2 : (ks.drop r).filter (fun x ↦ decide (x < i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rcases stop with h | h
    · rw [h, List.drop_length] at hx; simp at hx
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_drop] at hq
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      rw [List.getElem_drop]
      have : ks[r] ≤ ks[r + q] := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; simp
        · exact List.pairwise_iff_getElem.mp hs r (r + q) (by omega) (by omega) (by omega)
      simp only [decide_eq_true_eq]
      omega
  rw [h1, h2, List.append_nil, List.length_take]
  omega

@[expose] public def hdWrite (C : ℕ) : Stmt :=
  .seq (order74OpCells .div (C + 9) (C + 2) (C + 6))
  (.seq (storeWordDeref (C + 9) (C + 5) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 5) (C + 5) 1) (subConstCell C C 1))))

@[expose] public def hdAdv (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 2) (C + 2) 1) (addConstCell (C + 4) (C + 4) 1)

@[expose] public def hdBody (C : ℕ) : Stmt :=
  .seq (ltCell (C + 7) (C + 2) (C + 3))
    (iteCell (C + 7) (hdWrite C)
      (.seq (derefWordCell (C + 4) 0 (C + 8))
        (.seq (ltCell (C + 7) (C + 8) (C + 1)) (iteCell (C + 7) (hdWrite C) (hdAdv C)))))

@[expose] public def rgHeaders (C : ℕ) : Stmt := whileCell C (hdBody C)

@[expose] public def HdInv (C KEY HB K mr : ℕ) (ks : List ℕ) (m0 : Mem w) (g : ℕ × ℕ)
    (m : Mem w) : Prop :=
  g.1 ≤ mr + 1 ∧ g.2 ≤ K ∧ (∀ q, q < g.2 → ks.getD q 0 < g.1) ∧
  Holds m C (mr + 1 - g.1) ∧ Holds m (C + 1) g.1 ∧ Holds m (C + 2) g.2 ∧ Holds m (C + 3) K ∧
  Holds m (C + 4) (KEY + g.2) ∧ Holds m (C + 5) (HB + g.1) ∧ Holds m (C + 6) 2 ∧
  (∀ i, i < g.1 → Holds m (HB + i) (keysBelow37 ks i / 2)) ∧
  Keeps (C + 10) HB (HB + mr + 1) m0 m ∧ Same 0 C m0 m

@[expose] public def HdLay (w C KEY HB K mr : ℕ) : Prop :=
  C + 10 ≤ KEY ∧ C + 10 ≤ HB ∧ KEY + K < 2 ^ w ∧ HB + mr + 1 < 2 ^ w ∧
  (KEY + K ≤ HB ∨ HB + mr + 1 ≤ KEY) ∧ K < 2 ^ w

public theorem HdInv.scratch {C KEY HB K mr x : ℕ} {ks : List ℕ} {m0 m : Mem w} {g : ℕ × ℕ}
    {v : Value w} (lay : HdLay w C KEY HB K mr) (hx : C + 7 ≤ x ∧ x < C + 10)
    (h : HdInv C KEY HB K mr ks m0 g m) : HdInv C KEY HB K mr ks m0 g (cellUpdate m x v) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay
  obtain ⟨a1, a2, below, c0, c1, c2, c3, c4, c5, c6, done, kp, same⟩ := h
  exact ⟨a1, a2, below, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    fun i hi ↦ by have := done i hi; hread, kp.update (by omega) (Or.inl (by omega)),
    same.update (by omega) (Or.inr (by omega))⟩

public theorem hdWrite_step {C KEY HB K mr i r : ℕ} {ks : List ℕ} {m0 m : Mem w}
    (lay : HdLay w C KEY HB K mr) (hK : ks.length = K) (hs : ks.Pairwise (· ≤ ·))
    (hI : HdInv C KEY HB K mr ks m0 (i, r) m) (hi : i ≤ mr)
    (stop : r = K ∨ i ≤ ks.getD r 0) :
    MemSpec (hdWrite C) m fun cost m' ↦ HdInv C KEY HB K mr ks m0 (i + 1, r) m' ∧ cost = 32 := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay
  obtain ⟨-, hr, below, c0, c1, c2, c3, c4, c5, c6, done, kp, same⟩ := hI
  have hc : keysBelow37 ks i = r := keysBelow37_eq hs (by omega) below (by rw [hK]; exact stop)
  unfold hdWrite
  mstep order74DivCells_spec (a := r) (b := 2) c2 c6
  mstep storeWordDeref_spec (p := HB + i) (off := 0) (by hread) (by hread)
  mstep addConstCell_spec (by hread)
  mstep addConstCell_spec (by hread)
  mlast subConstCell_spec (a := mr + 1 - i) (k := 1) (by hread)
  refine ⟨⟨by omega, hr, fun q hq ↦ by have := below q hq; dsimp only; omega,
    by hread [show mr + 1 - i - 1 = mr + 1 - (i + 1) by omega], by hread, by hread, by hread,
    by hread, by hread [show HB + i + 1 = HB + (i + 1) by ring], by hread, ?_, by keeps_chain,
    by same_chain⟩, rfl⟩
  intro i' hi'
  by_cases h : i' < i
  · have := done i' h; hread
  · obtain rfl : i' = i := by dsimp only at hi'; omega
    rw [hc]; hread

public theorem hdBody_step {C KEY HB K mr i r : ℕ} {ks : List ℕ} {m0 m : Mem w}
    (lay : HdLay w C KEY HB K mr) (hK : ks.length = K) (hs : ks.Pairwise (· ≤ ·))
    (ksLt : ∀ q, q < K → ks.getD q 0 < 2 ^ w)
    (keysIn : ∀ q, q < K → Holds m0 (KEY + q) (ks.getD q 0))
    (hI : HdInv C KEY HB K mr ks m0 (i, r) m) (hi : i ≤ mr) :
    MemSpec (hdBody C) m fun cost m' ↦ ∃ g', HdInv C KEY HB K mr ks m0 g' m' ∧
      mr + 1 - g'.1 + (K - g'.2) < mr + 1 - i + (K - r) ∧
      cost + 4 + 64 * (mr + 1 - g'.1 + (K - g'.2)) ≤ 64 * (mr + 1 - i + (K - r)) := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay'
  have hI' := hI
  obtain ⟨-, hr, below, c0, c1, c2, c3, c4, c5, c6, done, kp, same⟩ := hI'
  unfold hdBody
  by_cases hrK : r < K
  · mstep ltCell_spec_lt (a := r) (b := K) c2 c3 hrK
    refine MemSpec.iteCell_nonzero (by hread) (one_ne_zero_word (by omega)) ?_ (by omega)
    have kr : Holds m (KEY + r) (ks.getD r 0) :=
      (kp.read (by omega) (by omega) (by omega)).trans (keysIn r hrK)
    have kv := ksLt r hrK
    mstep derefWordCell_spec (p := KEY + r) (off := 0) (by hread) (by hread)
    by_cases hlt : ks.getD r 0 < i
    · mstep ltCell_spec_lt (a := ks.getD r 0) (b := i) (by hread) (by hread) hlt
      refine MemSpec.iteCell_nonzero (by hread) (one_ne_zero_word (by omega)) ?_ (by omega)
      unfold hdAdv
      mstep addConstCell_spec (by hread)
      mlast addConstCell_spec (by hread)
      refine ⟨(i, r + 1), ⟨by omega, by omega, fun q hq ↦ ?_, by hread, by hread, by hread,
        by hread, by hread [show KEY + r + 1 = KEY + (r + 1) by ring], by hread, by hread,
        fun i' hi' ↦ by have := done i' hi'; hread, by keeps_chain, by same_chain⟩, by omega,
        by omega⟩
      by_cases h : q < r
      · exact below q h
      · obtain rfl : q = r := by dsimp only at hq; omega
        exact hlt
    · mstep ltCell_spec_ge (a := ks.getD r 0) (b := i) (by hread) (by hread) hlt
      refine MemSpec.iteCell_zero (by hread) ?_ (by omega)
      refine MemSpec.mono (hdWrite_step lay hK hs (HdInv.scratch lay (by omega)
        (HdInv.scratch lay (by omega) (HdInv.scratch lay (by omega) hI))) hi
        (Or.inr (by omega))) ?_
      rintro cost m' ⟨hI3, rfl⟩
      exact ⟨(i + 1, r), hI3, by dsimp only; omega, by dsimp only; omega⟩
  · mstep ltCell_spec_ge (a := r) (b := K) c2 c3 hrK
    refine MemSpec.iteCell_zero (by hread) ?_ (by omega)
    refine MemSpec.mono (hdWrite_step lay hK hs (HdInv.scratch lay (by omega) hI) hi
      (Or.inl (by omega))) ?_
    rintro cost m' ⟨hI3, rfl⟩
    exact ⟨(i + 1, r), hI3, by dsimp only; omega, by dsimp only; omega⟩

public theorem rgHeaders_spec {C KEY HB K mr : ℕ} {ks : List ℕ} {m : Mem w}
    (lay : HdLay w C KEY HB K mr) (hK : ks.length = K) (hs : ks.Pairwise (· ≤ ·))
    (ksLt : ∀ q, q < K → ks.getD q 0 < 2 ^ w)
    (keysIn : ∀ q, q < K → Holds m (KEY + q) (ks.getD q 0))
    (c0 : Holds m C (mr + 1)) (c1 : Holds m (C + 1) 0) (c2 : Holds m (C + 2) 0)
    (c3 : Holds m (C + 3) K) (c4 : Holds m (C + 4) KEY) (c5 : Holds m (C + 5) HB)
    (c6 : Holds m (C + 6) 2) :
    MemSpec (rgHeaders C) m fun cost m' ↦
      (∀ i, i ≤ mr → Holds m' (HB + i) (keysBelow37 ks i / 2)) ∧
      Keeps (C + 10) HB (HB + mr + 1) m m' ∧ Same 0 C m m' ∧
      cost ≤ 64 * (mr + 1 + K) + 3 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay'
  have start : HdInv C KEY HB K mr ks m (0, 0) m :=
    ⟨by omega, by omega, fun q hq ↦ by dsimp only at hq; omega, by simpa using c0, c1, c2, c3,
      by simpa using c4, by simpa using c5, c6, fun i hi ↦ by dsimp only at hi; omega,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ × ℕ) (HdInv C KEY HB K mr ks m)
    (fun g ↦ mr + 1 - g.1 + (K - g.2)) (fun g ↦ 64 * (mr + 1 - g.1 + (K - g.2))) (by omega)
    ?_ ?_ start) ?_
  · rintro g m' ⟨-, -, -, h0, -⟩
    exact ⟨_, h0⟩
  · rintro ⟨i, r⟩ m' v hI hv hz
    have hi : i ≤ mr := by
      by_contra hne
      rw [hI.2.2.2.1, show mr + 1 - i = 0 by omega] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    exact hdBody_step lay hK hs ksLt keysIn hI hi
  · rintro cost m' ⟨⟨i, r⟩, ⟨hi, hr, -, h0, -, -, -, -, -, -, done, kp, same⟩, hz, hc⟩
    have hi' : i = mr + 1 := by
      by_contra hne
      rw [h0] at hz
      exact ofNat_word_ne_zero (show 0 < mr + 1 - i by dsimp only at hi ⊢; omega) (by omega)
        (Value.word.inj (Option.some.inj hz))
    dsimp only at hi' done hc
    subst hi'
    exact ⟨fun i' hi'' ↦ done i' (by omega), kp, same, by simp at hc; omega⟩

@[expose] public def regroup37 (C : ℕ) : Stmt :=
  .seq (order74SortProgram C) (.seq (rgPairs (C + 14)) (rgHeaders (C + 23)))

@[expose] public def RgLay (w C OR OB a b out Sout K mr L : ℕ) : Prop :=
  C + 33 ≤ OR ∧ OR + K ≤ OB ∧ OB + K + 1 ≤ a ∧ a + K + 3 ≤ b ∧ b + K + 2 ≤ out ∧
  out + 3 * K ≤ Sout ∧ Sout + mr + 1 + 3 * L < 2 ^ w

public theorem regroup37_spec {w : ℕ} {R : ℕ → List (ℕ × ℕ)} {H mr C OR OB a b out Sout Rd : ℕ}
    {μ : List ℕ} {m : Mem w} (hR : ∀ i, CanonicalRuns (R i)) (hpad : ∀ i, mr ≤ i → R i = [])
    (hm : mr ≤ 2 ^ H)
    (lay : RgLay w C OR OB a b out Sout (targetEvents R H μ).length mr (Lt R mr μ))
    (digits : Rd ≤ w) (keys : (mr + 1) * ((targetEvents R H μ).length + 1) ≤ 2 ^ Rd)
    (bdFit : μ.length < 2 ^ w) (evIn : Stream37 m OR OB (targetEvents R H μ))
    (s0 : Holds m C (targetEvents R H μ).length) (s1 : Holds m (C + 1) 0)
    (s2 : Holds m (C + 2) OR) (s3 : Holds m (C + 3) OR) (s4 : Holds m (C + 4) Rd)
    (s5 : Holds m (C + 5) a) (s6 : Holds m (C + 6) b) (s7 : Holds m (C + 7) out)
    (p0 : Holds m (C + 14) (Lt R mr μ)) (p1 : Holds m (C + 15) out) (p2 : Holds m (C + 16) OB)
    (p3 : Holds m (C + 17) (Sout + mr + 1))
    (h0 : Holds m (C + 23) (mr + 1)) (h1 : Holds m (C + 24) 0) (h2 : Holds m (C + 25) 0)
    (h3 : Holds m (C + 26) (targetEvents R H μ).length)
    (h4 : Holds m (C + 27) (out + 2 * (targetEvents R H μ).length)) (h5 : Holds m (C + 28) Sout)
    (h6 : Holds m (C + 29) 2) :
    MemSpec (regroup37 C) m fun cost m' ↦
      RowList74 m' Sout (tRows R H μ mr) ∧ Same 0 C m m' ∧
      (∀ i, i < 2 ^ w → C + 33 ≤ i → (i < a - 1 ∨ out + 3 * (targetEvents R H μ).length ≤ i) →
        (i < Sout ∨ Sout + mr + 1 + 3 * Lt R mr μ ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      cost ≤ (20 * (targetEvents R H μ).length + 23) * Rd + 186 * (targetEvents R H μ).length +
        41 + (78 * Lt R mr μ + 3) + (64 * (mr + 1 + (targetEvents R H μ).length) + 3) := by
  set ev := targetEvents R H μ with hev
  set K := ev.length with hKdef
  set L := Lt R mr μ with hL
  have hK2 : K = 2 * L := targetEvents_length hR hpad hm μ
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lay
  set key : ℕ → ℕ := fun t ↦ (ev.getD t (0, 0)).1 with hkey
  have keyLt : ∀ t, t < K → key t < mr := by
    intro t ht
    simp only [hkey, List.getD_eq_getElem _ _ ht]
    exact targetEvents_row_lt hR hpad μ _ (List.getElem_mem ht)
  have hRdw : 2 ^ Rd ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have keysFit : ∀ i, i < K → (key i * 0 + key i) * K + i < 2 ^ Rd := by
    intro i hi
    have hk := keyLt i hi
    have e1 : (key i * 0 + key i) * K + i < (key i + 1) * K := by
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.one_mul]; omega
    have e2 : (key i + 1) * K ≤ (mr + 1) * (K + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have bdv : ∀ q, q < K → Holds m (OB + q) (ev.getD q (0, 0)).2 := by
    intro q hq
    have := (evIn q hq).2
    rwa [List.getD_eq_getElem _ _ hq]
  have rowv : ∀ q, q < K → Holds m (OR + q) (key q) := by
    intro q hq
    have := (evIn q hq).1
    simp only [hkey, List.getD_eq_getElem _ _ hq]
    exact this
  unfold regroup37
  refine MemSpec.bind (order74Sort_spec (k := K) (s := 0) (A := OR) (B := OR) (R := Rd) (a := a)
    (b := b) (out := out) (hi := key) (lo := key) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) keysFit s0 s1 s2 s3 s4 s5 s6 s7 rowv rowv) ?_
  rintro c1 m1 ⟨ord, hord0, outs, same1, fr1, cost1⟩
  have hord : IsStableOrder key K ord := by simpa using hord0
  have hordlen : ord.length = K := hord.length
  have rd1 (i : ℕ) (fi : i < 2 ^ w) (ci : C + 14 ≤ i) (wi : i < a - 1 ∨ b + K + 2 ≤ i)
      (wo : i < out ∨ out + 3 * K ≤ i) : m1 (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fr1 i fi ci wi wo
  have ordIn : ∀ r, r < 2 * L → Holds m1 (out + r) (ord.getD r 0) := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (outs r (by omega)).1
  have ordLt : ∀ r, r < 2 * L → ord.getD r 0 < K := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem _))
  have bd1 : ∀ q, q < K → Holds m1 (OB + q) (ev.getD q (0, 0)).2 := fun q hq ↦
    (rd1 _ (by omega) (by omega) (by omega) (by omega)).trans (bdv q hq)
  refine MemSpec.bind (rgPairs_spec (C := C + 14) (OUT := out) (OB := OB) (W := Sout + mr + 1)
    (L := L) (K := K) (ord := ord) (bdv := fun q ↦ (ev.getD q (0, 0)).2)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    ordIn ordLt bd1 ((rd1 _ (by omega) (by omega) (by omega) (by omega)).trans p0)
    ((rd1 _ (by omega) (by omega) (by omega) (by omega)).trans p1)
    ((rd1 _ (by omega) (by omega) (by omega) (by omega)).trans p2)
    ((rd1 _ (by omega) (by omega) (by omega) (by omega)).trans p3)) ?_
  rintro c2 m2 ⟨recs, kp2, same2, cost2⟩
  have rd2 (i : ℕ) (fi : i < 2 ^ w) (ci : C + 23 ≤ i)
      (wi : i < Sout + mr + 1 ∨ Sout + mr + 1 + 3 * L ≤ i) :
      m2 (BitVec.ofNat w i) = m1 (BitVec.ofNat w i) := kp2 i fi ci wi
  have keysIn : ∀ q, q < K → Holds m2 (out + 2 * K + q) ((ord.map key).getD q 0) := by
    intro q hq
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    refine (rd2 _ (by omega) (by omega) (by omega)).trans ?_
    have := (outs q (by omega)).2.2
    simpa using this
  have hc (i v : ℕ) (fi : i < 2 ^ w) (lo : C + 23 ≤ i) (hi : i < C + 33) (h : Holds m i v) :
      Holds m2 i v :=
    (rd2 _ fi lo (by omega)).trans ((rd1 _ fi (by omega) (by omega) (by omega)).trans h)
  refine MemSpec.mono (rgHeaders_spec (C := C + 23) (KEY := out + 2 * K) (HB := Sout) (K := K)
    (mr := mr) (ks := ord.map key)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ (by simp [hordlen])
    (stable_keys_sorted hord)
    (fun q hq ↦ by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
      have := keyLt _ (ordLt q (by omega) |> fun h ↦ by
        rwa [List.getD_eq_getElem _ _ (by omega)] at h)
      omega)
    keysIn (hc _ _ (by omega) (by omega) (by omega) h0) (hc _ _ (by omega) (by omega) (by omega) h1)
    (hc _ _ (by omega) (by omega) (by omega) h2) (hc _ _ (by omega) (by omega) (by omega) h3)
    (hc _ _ (by omega) (by omega) (by omega) h4) (hc _ _ (by omega) (by omega) (by omega) h5)
    (hc _ _ (by omega) (by omega) (by omega) h6)) ?_
  rintro c3 m3 ⟨hdr, kp3, same3, cost3⟩
  refine ⟨?_, ?_, ?_, by omega⟩
  · refine regroup_rowList hR hpad hm μ hord (by omega) bdFit hdr fun t ht ↦ ?_
    obtain ⟨r1, r2⟩ := recs t ht
    exact ⟨(kp3.read (by omega) (by omega) (by omega)).trans r1,
      (kp3.read (by omega) (by omega) (by omega)).trans r2⟩
  · intro i fi li ui
    rw [same3.read fi li (by omega), same2.read fi li (by omega), same1.read fi li (by omega)]
  · intro i fi ci w1 w2
    rw [kp3.read fi (by omega) (by omega), rd2 i fi (by omega) (by omega),
      rd1 i fi (by omega) (by omega) (by omega)]

end RegroupMachine

section Decode

variable {w : ℕ}

@[expose] public def decode37 (C : ℕ) : Stmt := .seq (diff37 C) (regroup37 (C + 32))

public theorem decode37_spec {R : ℕ → List (ℕ × ℕ)} {H mr C S OR OB DIR RT alo ahi a b out Sout Rd : ℕ}
    {μ : List ℕ} {m : Mem w} (hR : ∀ i, CanonicalRuns (R i)) (hpad : ∀ i, mr ≤ i → R i = [])
    (hm : mr ≤ 2 ^ H)
    (lay : DfLay w C RT S OR OB (targetEvents R H μ).length H alo ahi μ.length)
    (ctl : C + 65 ≤ RT)
    (rlay : RgLay w (C + 32) OR OB a b out Sout (targetEvents R H μ).length mr (Lt R mr μ))
    (digits : Rd ≤ w) (keys : (mr + 1) * ((targetEvents R H μ).length + 1) ≤ 2 ^ Rd)
    (bdFit : μ.length < 2 ^ w)
    (arena : ArenaIn37 m DIR R H alo ahi)
    (rt : ∀ t, t ≤ μ.length + 1 → Holds m (RT + t) (cid R H H 0 (tcol μ t)))
    (c2 : Holds m (C + 2) DIR) (c3 : Holds m (C + 3) OR) (c4 : Holds m (C + 4) OB)
    (c5 : Holds m (C + 5) 0) (c6 : Holds m (C + 6) 0) (c23 : Holds m (C + 23) 0)
    (c24 : Holds m (C + 24) (μ.length + 1)) (c25 : Holds m (C + 25) RT)
    (c26 : Holds m (C + 26) S) (c27 : Holds m (C + 27) H)
    (s0 : Holds m (C + 32) (targetEvents R H μ).length) (s1 : Holds m (C + 32 + 1) 0)
    (s2 : Holds m (C + 32 + 2) OR) (s3 : Holds m (C + 32 + 3) OR) (s4 : Holds m (C + 32 + 4) Rd)
    (s5 : Holds m (C + 32 + 5) a) (s6 : Holds m (C + 32 + 6) b) (s7 : Holds m (C + 32 + 7) out)
    (p0 : Holds m (C + 32 + 14) (Lt R mr μ)) (p1 : Holds m (C + 32 + 15) out)
    (p2 : Holds m (C + 32 + 16) OB) (p3 : Holds m (C + 32 + 17) (Sout + mr + 1))
    (h0 : Holds m (C + 32 + 23) (mr + 1)) (h1 : Holds m (C + 32 + 24) 0)
    (h2 : Holds m (C + 32 + 25) 0) (h3 : Holds m (C + 32 + 26) (targetEvents R H μ).length)
    (h4 : Holds m (C + 32 + 27) (out + 2 * (targetEvents R H μ).length))
    (h5 : Holds m (C + 32 + 28) Sout) (h6 : Holds m (C + 32 + 29) 2) :
    MemSpec (decode37 C) m fun cost m' ↦
      RowList74 m' Sout (tRows R H μ mr) ∧ Same 0 C m m' ∧
      cost ≤ 240 * totalVisits R H μ + 79 * (μ.length + 1) + 3 +
        ((20 * (targetEvents R H μ).length + 23) * Rd + 186 * (targetEvents R H μ).length +
          41 + (78 * Lt R mr μ + 3) + (64 * (mr + 1 + (targetEvents R H μ).length) + 3)) := by
  have lay' := lay
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, r1, r2⟩ := lay'
  unfold decode37
  refine MemSpec.bind (diff37_spec lay hR arena le_rfl rt c2 c3 c4 c5 c6 c23 c24 c25 c26 c27) ?_
  rintro c1 m1 ⟨evs, -, fr, same, cost1⟩
  have tr (x v : ℕ) (hx : x < 33) (h : Holds m (C + 32 + x) v) : Holds m1 (C + 32 + x) v :=
    (fr _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans h
  refine MemSpec.mono (regroup37_spec hR hpad hm rlay digits keys bdFit evs
    (tr 0 _ (by omega) s0) (tr 1 _ (by omega) s1) (tr 2 _ (by omega) s2) (tr 3 _ (by omega) s3)
    (tr 4 _ (by omega) s4) (tr 5 _ (by omega) s5) (tr 6 _ (by omega) s6) (tr 7 _ (by omega) s7)
    (tr 14 _ (by omega) p0) (tr 15 _ (by omega) p1) (tr 16 _ (by omega) p2)
    (tr 17 _ (by omega) p3) (tr 23 _ (by omega) h0) (tr 24 _ (by omega) h1)
    (tr 25 _ (by omega) h2) (tr 26 _ (by omega) h3) (tr 27 _ (by omega) h4)
    (tr 28 _ (by omega) h5) (tr 29 _ (by omega) h6)) ?_
  rintro c2' m2 ⟨rows, same2, -, cost2⟩
  exact ⟨rows, fun i fi li ui ↦ (same2.read fi li (by omega)).trans (same.read fi li ui),
    by omega⟩

public theorem decode37_cost {R : ℕ → List (ℕ × ℕ)} {mr H Rd cost : ℕ}
    (hR : ∀ i, CanonicalRuns (R i)) (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ H)
    (μ : List ℕ)
    (hc : cost ≤ 240 * totalVisits R H μ + 79 * (μ.length + 1) + 3 +
        ((20 * (targetEvents R H μ).length + 23) * Rd + 186 * (targetEvents R H μ).length +
          41 + (78 * Lt R mr μ + 3) + (64 * (mr + 1 + (targetEvents R H μ).length) + 3))) :
    cost ≤ 319 * (μ.length + 1) + 960 * H * Lt R mr μ + (40 * Lt R mr μ + 23) * Rd +
      650 * Lt R mr μ + 64 * mr + 117 := by
  have hv := totalVisits_le hR hpad hm μ
  rw [targetEvents_length hR hpad hm μ] at hc
  nlinarith

end Decode

section Controls

public theorem an12_stable :
    IsStableOrder (fun t ↦ ([(1, 0), (0, 1), (0, 2), (1, 3)] : List (ℕ × ℕ)).getD t (0, 0) |>.1)
      4 [1, 2, 0, 3] ∧
    ¬ IsStableOrder (fun t ↦ ([(1, 0), (0, 1), (0, 2), (1, 3)] : List (ℕ × ℕ)).getD t (0, 0) |>.1)
      4 [2, 1, 3, 0] ∧
    pairUp ([1, 2, 0, 3].map fun t ↦
      (([(1, 0), (0, 1), (0, 2), (1, 3)] : List (ℕ × ℕ)).getD t (0, 0)).2) = [(1, 2), (0, 3)] ∧
    pairUp ([2, 1, 3, 0].map fun t ↦
      (([(1, 0), (0, 1), (0, 2), (1, 3)] : List (ℕ × ℕ)).getD t (0, 0)).2) = [(2, 1), (3, 0)] := by
  refine ⟨⟨by decide, ?_⟩, ?_, by decide, by decide⟩
  · simp [StableBefore]
  · rintro ⟨-, h⟩
    simp [StableBefore] at h

public theorem perRowFilter_quadratic (mr : ℕ) :
    mr * (2 * mr) = 2 * mr ^ 2 ∧ 64 * (mr + 1 + 2 * mr) + 78 * mr ≤ 270 * (mr + 1) := by
  exact ⟨by ring, by omega⟩

end Controls

#print axioms ArenaIn37.toOk
#print axioms ArenaIn37.of_same
#print axioms cid_lt_card
#print axioms cid_zero_le_one
#print axioms child_lt37
#print axioms cid_lt_word
#print axioms beq_ofNat37
#print axioms eqCells37_spec
#print axioms FrameD37.refl
#print axioms FrameD37.trans
#print axioms FrameD37.update
#print axioms FrameD37.keeps
#print axioms Holds.keeps
#print axioms Stream37.snoc
#print axioms Stream37.congr
#print axioms visits_pos
#print axioms DStack37.pop
#print axioms DStack37.push
#print axioms DStack37.congr
#print axioms length_le_of_heights
#print axioms DShape.pop
#print axioms DShape.push
#print axioms DShape.length_le
#print axioms DsLay.facts
#print axioms DsCore.of_keeps
#print axioms DsCore.arena
#print axioms dsPop_spec
#print axioms dsSkip_spec
#print axioms dsEmit_spec
#print axioms dsRead1_spec
#print axioms dsRead2_spec
#print axioms dsPush_spec
#print axioms dsExpand_spec
#print axioms dsBody_step
#print axioms descend37_spec
#print axioms FrameD37.arena
#print axioms evPre_full
#print axioms evPre_succ
#print axioms evPre_length_mono
#print axioms dfSetup_spec
#print axioms dfBody_step
#print axioms diff37_spec
#print axioms diff37_cost
#print axioms an6_equal_roots
#print axioms filter_eq_range_filter
#print axioms stable_regroup
#print axioms filter_row_eq
#print axioms sortedEv_target
#print axioms targetEvents_row_lt
#print axioms pairUp_append
#print axioms pairUp_flatMap
#print axioms rowEvents_length
#print axioms pairUp_sortedEv
#print axioms flatten_getD_runsBefore
#print axioms rowList74_of_flat
#print axioms stable_keys_sorted
#print axioms keysBelow37_sortedEv
#print axioms pairUp_length
#print axioms pairUp_getD
#print axioms regroup_rowList
#print axioms rgPairBody_step
#print axioms rgPairs_spec
#print axioms keysBelow37_eq
#print axioms HdInv.scratch
#print axioms hdWrite_step
#print axioms hdBody_step
#print axioms rgHeaders_spec
#print axioms regroup37_spec
#print axioms decode37_spec
#print axioms decode37_cost
#print axioms an12_stable
#print axioms perRowFilter_quadratic

end BeyondImp037Decode
