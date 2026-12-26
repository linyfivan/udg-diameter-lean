module

public import BeyondImp038TrieAudit
public import BeyondImp038PersistentOrAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038Dict
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

@[expose] public def trieWalk (b base C : ℕ) : Stmt :=
  .seq (storeConstCell 2 (C + 14))
  (.seq (storeConstCell 0 (C + 15))
  (.seq (storeConstCell 1 (C + 16))
  (.seq (storeConstCell base (C + 10))
  (.seq (trieField b C 0)
  (.seq (trieField b C 1)
  (.seq (trieField b C 2) (trieField b C 3)))))))

@[expose] public def trieLook (b base C : ℕ) : Stmt :=
  .seq (trieWalk b base C)
  (.seq (derefWordCell (C + 10) 2 (C + 5)) (derefWordCell (C + 10) 3 (C + 6)))

@[expose] public def trieSet (b base C : ℕ) : Stmt :=
  .seq (trieWalk b base C)
  (.seq (storeWordDeref (C + 16) (C + 10) 2) (storeWordDeref (C + 4) (C + 10) 3))

public theorem trieWalk_spec {w b base C cnt cap : ℕ} {F : Key → Option ℕ} {m : Mem w}
    {k : Key} {N₀ : NodeMap}
    (cur : Holds m (C + 7) (base + 4 * cnt)) (cells₀ : TrieCells b base m F N₀ cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) :
    MemSpec (trieWalk b base C) m fun c m' ↦ ∃ N cnt',
      WalkSt b base C F m N₀ cnt (keyPath b k) (keyPath b k) N cnt' m' ∧
      c ≤ 348 * b + 52 := by
  have bfit : b < 2 ^ w := lt_of_le_of_lt bw Nat.lt_two_pow_self
  have pw : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) bw
  have r1 := hk.1
  have r2 := hk.2.1
  have r3 := hk.2.2.1
  have r4 := hk.2.2.2
  have hP := keyPath_length b k
  have one := cells₀.one_le
  unfold trieWalk
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (trieField_spec (b := b) (base := base) (C := C) (F := F) (m₀ := m)
    (N₀ := N₀) (cnt₀ := cnt) (N := N₀) (cnt := cnt) (pre := []) (P := keyPath b k)
    (T := bitsLSB b k.1) ?_ (by omega)
    (t := 0) (k := k.1) (by hread) (by omega) bfit rfl
    ⟨bitsLSB b k.2.1 ++ bitsLSB b k.2.2.1 ++ bitsLSB b k.2.2.2,
      by simp [keyPath, List.append_assoc]⟩) ?_
  · exact {
      cells := cells₀.congr fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]
      cursor := by hread
      node := ⟨0, cells₀.root, by simp only [mul_zero, Nat.add_zero]; hread⟩
      two := by hread
      zero := by hread
      one := by hread
      pref := List.nil_prefix
      cntLo := le_rfl
      cntHi := by simp
      old := fun _ ↦ ⟨rfl, rfl⟩
      low := fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
      frame := fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other]
      lay := lay
      room := by rw [hP]; omega
      closed₀ := cells₀.closed }
  rintro c1 m1 ⟨N1, cnt1, st1, hc1⟩
  refine MemSpec.bind (trieField_spec (T := bitsLSB b k.1 ++ bitsLSB b k.2.1) st1 (by omega)
    (t := 1) (k := k.2.1) ((st1.low.read (by omega) (by omega) (by omega)).trans k2)
    (by omega) bfit rfl
    ⟨bitsLSB b k.2.2.1 ++ bitsLSB b k.2.2.2, by simp [keyPath, List.append_assoc]⟩) ?_
  rintro c2 m2 ⟨N2, cnt2, st2, hc2⟩
  refine MemSpec.bind (trieField_spec
    (T := bitsLSB b k.1 ++ bitsLSB b k.2.1 ++ bitsLSB b k.2.2.1) st2 (by omega)
    (t := 2) (k := k.2.2.1) ((st2.low.read (by omega) (by omega) (by omega)).trans k3)
    (by omega) bfit rfl ⟨bitsLSB b k.2.2.2, by simp [keyPath, List.append_assoc]⟩) ?_
  rintro c3 m3 ⟨N3, cnt3, st3, hc3⟩
  refine MemSpec.mono (trieField_spec (T := keyPath b k) st3 (by omega)
    (t := 3) (k := k.2.2.2) ((st3.low.read (by omega) (by omega) (by omega)).trans k4)
    (by omega) bfit rfl List.prefix_rfl) ?_
  rintro c4 m4 ⟨N, cnt', st, hc4⟩
  exact ⟨N, cnt', st, by omega⟩

public theorem trieLook_spec {w b base C cnt cap : ℕ} {F : Key → Option ℕ} {m : Mem w}
    {k : Key} (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) :
    MemSpec (trieLook b base C) m fun c m' ↦ ∃ cnt',
      Holds m' (C + 5) (if (F k).isSome then 1 else 0) ∧ Holds m' (C + 6) ((F k).getD 0) ∧
      TrieRep b base C m' F cnt' ∧ cnt ≤ cnt' ∧ cnt' ≤ cnt + 4 * b ∧
      ((F k).isSome → cnt' = cnt) ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧
      c ≤ 348 * b + 66 := by
  obtain ⟨hcur, N₀, cells₀⟩ := rep
  unfold trieLook
  refine MemSpec.bind (trieWalk_spec hcur cells₀ lay capOK capFit bw hk k1 k2 k3 k4) ?_
  rintro c1 m1 ⟨N, cnt', st, hc1⟩
  obtain ⟨iL, hiL, hnodeL⟩ := st.node
  obtain ⟨hpres, hpay⟩ := st.cells.key k hk iL hiL
  have iLlt := st.cells.lt _ _ hiL
  have hfit := st.fitW
  have hhi := st.cntHi
  have hlo := st.cntLo
  have hP := keyPath_length b k
  rw [hP] at hhi
  have cur1 := st.cursor
  mstep derefWordCell_spec hnodeL hpres
  mlast derefWordCell_spec (by hread) (by hread)
  refine ⟨cnt', by hread, by hread,
    ⟨by hread, N, st.cells.congr fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]⟩,
    hlo, by omega, ?_, ?_, ?_, by omega⟩
  · intro hs
    exact (st.old (cells₀.keyNode k hk (Option.isSome_iff_ne_none.mp hs))).2
  · exact st.low.trans fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
  · exact st.frame.trans fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other]

public theorem trieSet_spec {w b base C cnt cap pv : ℕ} {F : Key → Option ℕ} {m : Mem w}
    {k : Key} (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieSet b base C) m fun c m' ↦ ∃ cnt',
      TrieRep b base C m' (Function.update F k (some pv)) cnt' ∧ cnt ≤ cnt' ∧
      cnt' ≤ cnt + 4 * b ∧ ((F k).isSome → cnt' = cnt) ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧
      c ≤ 348 * b + 66 := by
  obtain ⟨hcur, N₀, cells₀⟩ := rep
  unfold trieSet
  refine MemSpec.bind (trieWalk_spec hcur cells₀ lay capOK capFit bw hk k1 k2 k3 k4) ?_
  rintro c1 m1 ⟨N, cnt', st, hc1⟩
  obtain ⟨iL, hiL, hnodeL⟩ := st.node
  have iLlt := st.cells.lt _ _ hiL
  have hfit := st.fitW
  have hhi := st.cntHi
  have hlo := st.cntLo
  have hP := keyPath_length b k
  rw [hP] at hhi
  have cur1 := st.cursor
  have one1 := st.one
  have pv1 : Holds m1 (C + 4) pv := (st.low.read (by omega) (by omega) (by omega)).trans pvCell
  mstep storeWordDeref_spec one1 hnodeL
  mlast storeWordDeref_spec (by hread) (by hread)
  refine ⟨cnt', ⟨by hread, N, st.cells.insert hk hiL hpv
      (fun a h1 h2 h3 h4 ↦ by simp (disch := omega) only [cellUpdate_other])
      (by hread) (by hread)⟩, hlo, by omega, ?_, ?_, ?_, by omega⟩
  · intro hs
    exact (st.old (cells₀.keyNode k hk (Option.isSome_iff_ne_none.mp hs))).2
  · exact st.low.trans fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
  · exact st.frame.trans fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other]

@[expose] public def dictMap (d : List DEnt) : Key → Option ℕ :=
  fun q ↦ dLook q.1 q.2.1 q.2.2.1 q.2.2.2 d

@[expose] public def cacheMap (cs : List CEnt) : Key → Option ℕ :=
  fun q ↦ cLook q.1 q.2.1 q.2.2.1 q.2.2.2 cs

public theorem dictMap_cons (d : List DEnt) (h k l r i : ℕ) :
    dictMap (⟨h, k, l, r, i⟩ :: d) = Function.update (dictMap d) (h, k, l, r) (some i) := by
  funext q
  obtain ⟨q1, q2, q3, q4⟩ := q
  by_cases e : (q1, q2, q3, q4) = (h, k, l, r)
  · rw [e, Function.update_self]
    simp [dictMap, dLook]
  · rw [Function.update_of_ne e]
    simp only [Prod.mk.injEq] at e
    simp only [dictMap, dLook]
    split_ifs with hh
    · exfalso; omega
    · rfl

public theorem cacheMap_cons (cs : List CEnt) (h k a b u : ℕ) :
    cacheMap (⟨h, k, a, b, u⟩ :: cs) = Function.update (cacheMap cs) (h, k, a, b) (some u) := by
  funext q
  obtain ⟨q1, q2, q3, q4⟩ := q
  by_cases e : (q1, q2, q3, q4) = (h, k, a, b)
  · rw [e, Function.update_self]
    simp [cacheMap, cLook]
  · rw [Function.update_of_ne e]
    simp only [Prod.mk.injEq] at e
    simp only [cacheMap, cLook]
    split_ifs with hh
    · exfalso; omega
    · rfl

public theorem dictMap_nil : dictMap [] = fun _ ↦ none := rfl

public theorem cacheMap_nil : cacheMap [] = fun _ ↦ none := rfl

public structure DictLayout38 where

  b : ℕ

  X : ℕ

  Cd : ℕ

  Cc : ℕ

  Bd : ℕ
  capD : ℕ

  Bc : ℕ
  capC : ℕ

  inv : ℕ
  capI : ℕ

public structure DictLayout38.OK (w : ℕ) (L : DictLayout38) : Prop where
  xd : L.X + 8 ≤ L.Cd
  dc : L.Cd + 17 ≤ L.Cc
  cb : L.Cc + 17 ≤ L.Bd
  bb : L.Bd + 4 * L.capD ≤ L.Bc
  bi : L.Bc + 4 * L.capC ≤ L.inv
  top : L.inv + 2 * L.capI < 2 ^ w
  bw : L.b + 1 ≤ w
  idb : L.capI ≤ 2 ^ L.b

public structure DictRep38 {w : ℕ} (L : DictLayout38) (m : Mem w) (st : PState) (cD cC : ℕ) :
    Prop where
  fresh : Holds m L.X st.fresh
  freshPos : 0 < st.fresh
  freshCap : st.fresh < L.capI
  ids : ∀ e ∈ st.dict, 0 < e.id ∧ e.id < st.fresh
  dict : TrieRep L.b L.Bd L.Cd m (dictMap st.dict) cD
  cache : TrieRep L.b L.Bc L.Cc m (cacheMap st.cache) cC
  capD : cD ≤ L.capD
  capC : cC ≤ L.capC
  inv : ∀ e ∈ st.dict, Holds m (L.inv + 2 * e.id) e.l ∧ Holds m (L.inv + 2 * e.id + 1) e.r

section Rep
variable {w : ℕ} {L : DictLayout38} {m m' : Mem w} {st : PState} {cD cC : ℕ}

@[expose] public def Owned38 (L : DictLayout38) (a : ℕ) : Prop :=
  a = L.X ∨ a = L.Cd + 7 ∨ a = L.Cc + 7 ∨ L.Bd ≤ a

public theorem DictRep38.congr (ok : L.OK w) (h : DictRep38 L m st cD cC)
    (same : ∀ a, a < 2 ^ w → Owned38 L a → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) :
    DictRep38 L m' st cD cC := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ok
  have hc := h.capD
  have hc' := h.capC
  have hf := h.freshCap
  exact {
    fresh := (same _ (by omega) (Or.inl rfl)).trans h.fresh
    freshPos := h.freshPos
    freshCap := h.freshCap
    ids := h.ids
    dict := h.dict.congr (same _ (by omega) (Or.inr (Or.inl rfl)))
      fun a h1 h2 ↦ same a (by omega) (Or.inr (Or.inr (Or.inr h1)))
    cache := h.cache.congr (same _ (by omega) (Or.inr (Or.inr (Or.inl rfl))))
      fun a h1 h2 ↦ same a (by omega) (Or.inr (Or.inr (Or.inr (by omega))))
    capD := h.capD
    capC := h.capC
    inv := fun e he ↦ by
      have := (h.ids e he).2
      exact ⟨(same _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))).trans (h.inv e he).1,
        (same _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))).trans (h.inv e he).2⟩ }

public theorem DictRep38.dictStep (ok : L.OK w) (h : DictRep38 L m st cD cC) {cD' : ℕ}
    (low : Same 0 (L.Cd + 5) m m') (keep : Keeps (L.Cd + 17) L.Bd (L.Bd + 4 * cD') m m')
    (hcap : cD' ≤ L.capD) :
    Holds m' L.X st.fresh ∧ TrieRep L.b L.Bc L.Cc m' (cacheMap st.cache) cC ∧
    ∀ e ∈ st.dict, Holds m' (L.inv + 2 * e.id) e.l ∧ Holds m' (L.inv + 2 * e.id + 1) e.r := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ok
  have hc' := h.capC
  have hf := h.freshCap
  refine ⟨(low.read (by omega) (by omega) (by omega)).trans h.fresh,
    h.cache.congr (keep.read (by omega) (by omega) (by omega))
      fun a h1 h2 ↦ keep.read (by omega) (by omega) (by omega), fun e he ↦ ?_⟩
  have := (h.ids e he).2
  exact ⟨(keep.read (by omega) (by omega) (by omega)).trans (h.inv e he).1,
    (keep.read (by omega) (by omega) (by omega)).trans (h.inv e he).2⟩

public theorem DictRep38.cacheStep (ok : L.OK w) (h : DictRep38 L m st cD cC) {cC' : ℕ}
    (low : Same 0 (L.Cc + 5) m m') (keep : Keeps (L.Cc + 17) L.Bc (L.Bc + 4 * cC') m m')
    (hcap : cC' ≤ L.capC) :
    Holds m' L.X st.fresh ∧ TrieRep L.b L.Bd L.Cd m' (dictMap st.dict) cD ∧
    ∀ e ∈ st.dict, Holds m' (L.inv + 2 * e.id) e.l ∧ Holds m' (L.inv + 2 * e.id + 1) e.r := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ok
  have hc := h.capD
  have hf := h.freshCap
  refine ⟨(low.read (by omega) (by omega) (by omega)).trans h.fresh,
    h.dict.congr (low.read (by omega) (by omega) (by omega))
      fun a h1 h2 ↦ keep.read (by omega) (by omega) (by omega), fun e he ↦ ?_⟩
  have := (h.ids e he).2
  exact ⟨(keep.read (by omega) (by omega) (by omega)).trans (h.inv e he).1,
    (keep.read (by omega) (by omega) (by omega)).trans (h.inv e he).2⟩

end Rep

private theorem eval_add_nat {w a c : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (a + c))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

local macro "fr2 " low:term:max keep:term:max : tactic => `(tactic| (
  intro i fi li ui
  try simp (disch := omega) only [cellUpdate_other]
  first
  | rw [$low i fi (by omega) (by omega)]
  | rw [$keep i fi (by omega) (by omega)]
  try simp (disch := omega) only [cellUpdate_other]))

@[expose] public def internPair38 (L : DictLayout38) : Stmt :=
  .seq (wordOpCells .add (L.X + 1) (L.Cd + 2) (L.Cd + 3))
  (iteCell (L.X + 1)
    (storeConstCell 0 (L.Cd + 6))
    (.seq (copyWordCell L.X (L.Cd + 4))
    (.seq (trieLookupOrInsert L.b L.Bd L.Cd)
      (iteCell (L.Cd + 5)
        (.seq (wordOpCells .add (L.X + 1) L.X L.X)
        (.seq (addConstCell (L.X + 1) (L.X + 1) L.inv)
        (.seq (storeWordDeref (L.Cd + 2) (L.X + 1) 0)
        (.seq (storeWordDeref (L.Cd + 3) (L.X + 1) 1) (addConstCell L.X L.X 1)))))
        (storeConstCell 0 (L.X + 2))))))

public theorem internPair38_spec {w : ℕ} {L : DictLayout38} (ok : L.OK w) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) {h k l r : ℕ}
    (hk : InRange L.b (h, k, l, r)) (capD : cD + 4 * L.b ≤ L.capD)
    (capI : st.fresh + 1 < L.capI)
    (c1 : Holds m L.Cd h) (c2 : Holds m (L.Cd + 1) k) (c3 : Holds m (L.Cd + 2) l)
    (c4 : Holds m (L.Cd + 3) r) :
    MemSpec (internPair38 L) m fun c m' ↦ ∃ cD',
      Holds m' (L.Cd + 6) (internPair h k l r st).1 ∧
      DictRep38 L m' (internPair h k l r st).2 cD' cC ∧ cD ≤ cD' ∧ cD' ≤ cD + 4 * L.b ∧
      Same 0 L.X m m' ∧ Same (L.X + 3) (L.Cd + 4) m m' ∧ Same (L.Cd + 17) L.Bd m m' ∧
      Same (L.Bd + 4 * cD') (L.inv + 2 * st.fresh) m m' ∧
      Same (L.inv + 2 * st.fresh + 2) (2 ^ w) m m' ∧ c ≤ 348 * L.b + 132 := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  have hfc := rep.freshCap
  have hfp := rep.freshPos
  have hfr := rep.fresh
  have hcD := rep.capD
  have hcC := rep.capC
  have r1 : h < 2 ^ L.b := hk.1
  have r2 : k < 2 ^ L.b := hk.2.1
  have r3 : l < 2 ^ L.b := hk.2.2.1
  have r4 : r < 2 ^ L.b := hk.2.2.2
  have p1 : 2 ^ (L.b + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) o7
  rw [pow_succ] at p1
  have bw : L.b ≤ w := by omega
  unfold internPair38
  by_cases hz : l = 0 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have e0 : internPair h k 0 0 st = (0, st) := by simp [internPair]
    rw [e0]
    mstep wordOpCells_spec c3 c4 eval_add_nat
    refine MemSpec.iteCell_zero (by show Holds _ (L.X + 1) 0; hread) ?_ (by omega)
    mlast storeConstCell_spec
    refine ⟨cD, by hread, rep.congr ok fun a ha ho ↦ ?_, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_,
      by omega⟩
    · rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]
    all_goals intro i fi li ui; simp (disch := omega) only [cellUpdate_other]
  · have hpos : 0 < l + r := by omega
    mstep wordOpCells_spec c3 c4 eval_add_nat
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w (l + r)) (by hread)
      (ofNat_word_ne_zero hpos (by omega)) ?_ (by omega)
    mstep copyWordCell_spec (v := BitVec.ofNat w st.fresh) (by hread)
    have rep1 : DictRep38 L (cellUpdate (cellUpdate m (L.X + 1) (.word (BitVec.ofNat w (l + r))))
        (L.Cd + 4) (.word (BitVec.ofNat w st.fresh))) st cD cC :=
      rep.congr ok fun a ha ho ↦ by
        rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]
    have hF : dictMap st.dict (h, k, l, r) = dLook h k l r st.dict := rfl
    cases hd : dLook h k l r st.dict with
    | some i =>
      have eI : internPair h k l r st = (i, st) := by simp [internPair, hz, hd]
      rw [eI]
      refine MemSpec.bind (trieLookupOrInsert_hit (cap := L.capD) (pv := st.fresh) (v := i)
        (k := ((h, k, l, r) : Key)) (hF.trans hd) rep1.dict
        (by omega) (by omega) (by omega) bw hk (by omega)
        (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
      rintro c2 m2 ⟨g5, g6, rep2, low2, keep2, hc2⟩
      obtain ⟨f2, cache2, inv2⟩ := rep1.dictStep ok low2 keep2 hcD
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) g5
        (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
      mlast storeConstCell_spec
      have R2 : DictRep38 L m2 st cD cC :=
        { fresh := f2, freshPos := hfp, freshCap := hfc, ids := rep.ids, dict := rep2,
          cache := cache2, capD := hcD, capC := hcC, inv := inv2 }
      refine ⟨cD, by hread, R2.congr ok fun a ha ho ↦ ?_, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_,
        by omega⟩
      · rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]
      all_goals fr2 low2 keep2
    | none =>
      have eI : internPair h k l r st = (st.fresh, { st with
          dict := ⟨h, k, l, r, st.fresh⟩ :: st.dict, fresh := st.fresh + 1 }) := by
        simp [internPair, hz, hd]
      rw [eI]
      refine MemSpec.bind (trieLookupOrInsert_miss (cap := L.capD) (pv := st.fresh)
        (k := ((h, k, l, r) : Key)) (hF.trans hd) rep1.dict
        (by omega) (by omega) (by omega) bw hk (by omega)
        (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
      rintro c2 m2 ⟨cD', g5, g6, rep2, lo2, hi2, low2, keep2, hc2⟩
      obtain ⟨f2, cache2, inv2⟩ := rep1.dictStep ok low2 keep2 (by omega)
      have l2 : Holds m2 (L.Cd + 2) l := (low2.read (by omega) (by omega) (by omega)).trans
        (by hread)
      have r2' : Holds m2 (L.Cd + 3) r := (low2.read (by omega) (by omega) (by omega)).trans
        (by hread)
      refine MemSpec.iteCell_zero (by show Holds _ (L.Cd + 5) 0; exact g5) ?_ (by omega)
      mstep wordOpCells_spec f2 f2 eval_add_nat
      mstep addConstCell_spec (by hread)
      mstep storeWordDeref_spec (v := BitVec.ofNat w l) (p := L.inv + 2 * st.fresh) (by hread)
        (by show Holds _ _ (L.inv + 2 * st.fresh)
            rw [show L.inv + 2 * st.fresh = st.fresh + st.fresh + L.inv by ring]; hread)
      mstep storeWordDeref_spec (v := BitVec.ofNat w r) (p := L.inv + 2 * st.fresh) (by hread)
        (by show Holds _ _ (L.inv + 2 * st.fresh)
            rw [show L.inv + 2 * st.fresh = st.fresh + st.fresh + L.inv by ring]; hread)
      mlast addConstCell_spec (by hread)
      refine ⟨cD', by hread, ?_, lo2, hi2, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · exact {
          fresh := by hread
          freshPos := Nat.succ_pos _
          freshCap := capI
          ids := fun e he ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · exact ⟨hfp, Nat.lt_succ_self _⟩
            · have := rep.ids e he; exact ⟨this.1, by show e.id < st.fresh + 1; omega⟩
          dict := by
            show TrieRep _ _ _ _ (dictMap (⟨h, k, l, r, st.fresh⟩ :: st.dict)) _
            rw [dictMap_cons]
            exact rep2.congr (by simp (disch := omega) only [cellUpdate_other])
              fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]
          cache := cache2.congr (by simp (disch := omega) only [cellUpdate_other])
              fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]
          capD := by omega
          capC := hcC
          inv := fun e he ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · show Holds _ (L.inv + 2 * st.fresh) l ∧ Holds _ (L.inv + 2 * st.fresh + 1) r
              exact ⟨by hread, by hread⟩
            · have := (rep.ids e he).2
              have v := inv2 e he
              have v0 := v.1
              have v1 := v.2
              exact ⟨by hread, by hread⟩ }
      all_goals fr2 low2 keep2

@[expose] public def kids38 (L : DictLayout38) : Stmt :=
  iteCell (L.X + 3)
    (.seq (storeConstCell 0 (L.X + 4)) (storeConstCell 0 (L.X + 5)))
    (.seq (wordOpCells .add (L.X + 6) (L.X + 3) (L.X + 3))
    (.seq (addConstCell (L.X + 6) (L.X + 6) L.inv)
    (.seq (derefWordCell (L.X + 6) 0 (L.X + 4)) (derefWordCell (L.X + 6) 1 (L.X + 5)))))

public theorem kids_pre_of_rep {d : List DEnt} {h k a : ℕ} {x : List Bool}
    (hr : Rep d (h + 1) k a x) : a = 0 ∨ ∃ e ∈ d, e.h = h + 1 ∧ e.k = k ∧ e.id = a := by
  cases hr with
  | zero => exact Or.inl rfl
  | node _ _ e x y he hh hk _ _ => exact Or.inr ⟨e, he, hh, hk, rfl⟩

public theorem kids38_spec {w : ℕ} {L : DictLayout38} (ok : L.OK w) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    {h k a : ℕ} (ha : a = 0 ∨ ∃ e ∈ st.dict, e.h = h ∧ e.k = k ∧ e.id = a)
    (aCell : Holds m (L.X + 3) a) :
    MemSpec (kids38 L) m fun c m' ↦
      Holds m' (L.X + 4) (kids st.dict h k a).1 ∧ Holds m' (L.X + 5) (kids st.dict h k a).2 ∧
      DictRep38 L m' st cD cC ∧ Keeps 0 (L.X + 4) (L.X + 7) m m' ∧ c ≤ 30 := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  have hfc := rep.freshCap
  unfold kids38
  rcases ha with rfl | ⟨e, he, rfl, rfl, rfl⟩
  · have e0 : kids st.dict h k 0 = (0, 0) := by simp [kids]
    rw [e0]
    refine MemSpec.iteCell_zero (by show Holds _ (L.X + 3) 0; exact aCell) ?_ (by omega)
    mstep storeConstCell_spec
    mlast storeConstCell_spec
    refine ⟨by hread, by hread, rep.congr ok fun a ha ho ↦ ?_, ?_, by omega⟩
    · rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]
    · intro i fi ci wi; simp (disch := omega) only [cellUpdate_other]
  · rw [kids_of_mem wf he]
    obtain ⟨i0, i1⟩ := rep.ids e he
    obtain ⟨v0, v1⟩ := rep.inv e he
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w e.id) aCell
      (ofNat_word_ne_zero i0 (by omega)) ?_ (by omega)
    mstep wordOpCells_spec aCell aCell eval_add_nat
    mstep addConstCell_spec (by hread)
    mstep derefWordCell_spec (v := BitVec.ofNat w e.l) (p := L.inv + 2 * e.id)
      (by show Holds _ _ (L.inv + 2 * e.id)
          rw [show L.inv + 2 * e.id = e.id + e.id + L.inv by ring]; hread) (by hread)
    mlast derefWordCell_spec (v := BitVec.ofNat w e.r) (p := L.inv + 2 * e.id)
      (by show Holds _ _ (L.inv + 2 * e.id)
          rw [show L.inv + 2 * e.id = e.id + e.id + L.inv by ring]; hread) (by hread)
    refine ⟨by hread, by hread, rep.congr ok fun a ha ho ↦ ?_, ?_, by omega⟩
    · rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]
    · intro i fi ci wi; simp (disch := omega) only [cellUpdate_other]

@[expose] public def orCacheLook38 (L : DictLayout38) : Stmt := trieLook L.b L.Bc L.Cc

@[expose] public def orCacheAdd38 (L : DictLayout38) : Stmt := trieSet L.b L.Bc L.Cc

public theorem orCacheLook38_spec {w : ℕ} {L : DictLayout38} (ok : L.OK w) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (capC : cC + 4 * L.b ≤ L.capC)
    {h k a b : ℕ} (hk : InRange L.b (h, k, a, b))
    (c1 : Holds m L.Cc h) (c2 : Holds m (L.Cc + 1) k) (c3 : Holds m (L.Cc + 2) a)
    (c4 : Holds m (L.Cc + 3) b) :
    MemSpec (orCacheLook38 L) m fun c m' ↦ ∃ cC',
      Holds m' (L.Cc + 5) (if (cLook h k a b st.cache).isSome then 1 else 0) ∧
      Holds m' (L.Cc + 6) ((cLook h k a b st.cache).getD 0) ∧
      DictRep38 L m' st cD cC' ∧ cC ≤ cC' ∧ cC' ≤ cC + 4 * L.b ∧
      ((cLook h k a b st.cache).isSome → cC' = cC) ∧
      Same 0 (L.Cc + 5) m m' ∧ Keeps (L.Cc + 17) L.Bc (L.Bc + 4 * cC') m m' ∧
      c ≤ 348 * L.b + 66 := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  unfold orCacheLook38
  refine MemSpec.mono (trieLook_spec (cap := L.capC) (k := ((h, k, a, b) : Key)) rep.cache
    (by omega) capC (by omega) (by omega) hk c1 c2 c3 c4) ?_
  rintro c m' ⟨cC', g5, g6, rep', lo, hi, hit, low, keep, hc⟩
  obtain ⟨f', dict', inv'⟩ := rep.cacheStep ok low keep (by omega)
  exact ⟨cC', g5, g6,
    { fresh := f', freshPos := rep.freshPos, freshCap := rep.freshCap, ids := rep.ids,
      dict := dict', cache := rep', capD := rep.capD, capC := by omega, inv := inv' },
    lo, hi, hit, low, keep, hc⟩

public theorem orCacheLook38_decode (o : Option ℕ) :
    o = if (if o.isSome then 1 else 0) = 1 then some (o.getD 0) else none := by
  cases o <;> simp

public theorem orCacheAdd38_spec {w : ℕ} {L : DictLayout38} (ok : L.OK w) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (capC : cC + 4 * L.b ≤ L.capC)
    {h k a b u : ℕ} (hk : InRange L.b (h, k, a, b)) (hu : u < 2 ^ w)
    (c1 : Holds m L.Cc h) (c2 : Holds m (L.Cc + 1) k) (c3 : Holds m (L.Cc + 2) a)
    (c4 : Holds m (L.Cc + 3) b) (c5 : Holds m (L.Cc + 4) u) :
    MemSpec (orCacheAdd38 L) m fun c m' ↦ ∃ cC',
      DictRep38 L m' (addCache h k a b u st) cD cC' ∧ cC ≤ cC' ∧ cC' ≤ cC + 4 * L.b ∧
      ((cLook h k a b st.cache).isSome → cC' = cC) ∧
      Same 0 (L.Cc + 5) m m' ∧ Keeps (L.Cc + 17) L.Bc (L.Bc + 4 * cC') m m' ∧
      c ≤ 348 * L.b + 66 := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  unfold orCacheAdd38
  refine MemSpec.mono (trieSet_spec (cap := L.capC) (k := ((h, k, a, b) : Key)) rep.cache
    (by omega) capC (by omega) (by omega) hk hu c1 c2 c3 c4 c5) ?_
  rintro c m' ⟨cC', rep', lo, hi, hit, low, keep, hc⟩
  obtain ⟨f', dict', inv'⟩ := rep.cacheStep ok low keep (by omega)
  refine ⟨cC', ?_, lo, hi, hit, low, keep, hc⟩
  have rep'' : TrieRep L.b L.Bc L.Cc m' (cacheMap (⟨h, k, a, b, u⟩ :: st.cache)) cC' := by
    rw [cacheMap_cons]; exact rep'
  exact
    { fresh := f', freshPos := rep.freshPos, freshCap := rep.freshCap, ids := rep.ids,
      dict := dict', cache := rep'', capD := rep.capD, capC := by omega, inv := inv' }

@[expose] public def dictInit38 (L : DictLayout38) : Stmt :=
  .seq (storeConstCell 1 L.X) (.seq (trieInit L.Bd L.Cd) (trieInit L.Bc L.Cc))

public theorem dictInit38_spec {w : ℕ} {L : DictLayout38} (ok : L.OK w) {m : Mem w}
    (hD : 1 ≤ L.capD) (hC : 1 ≤ L.capC) (hI : 1 < L.capI) :
    MemSpec (dictInit38 L) m fun c m' ↦ DictRep38 L m' PState.empty 1 1 ∧
      Same 0 L.X m m' ∧ Same (L.X + 1) (L.Cd + 7) m m' ∧ c = 33 := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  unfold dictInit38
  mstep storeConstCell_spec
  refine MemSpec.bind (trieInit_spec (b := L.b) (base := L.Bd) (C := L.Cd) (by omega)
    (by omega)) ?_
  rintro c1 m1 ⟨repD, lowD, keepD, rfl⟩
  refine MemSpec.mono (trieInit_spec (b := L.b) (base := L.Bc) (C := L.Cc) (by omega)
    (by omega)) ?_
  rintro c2 m2 ⟨repC, lowC, keepC, rfl⟩
  refine ⟨{ fresh := ?_, freshPos := Nat.one_pos, freshCap := hI, ids := by simp [PState.empty],
            dict := repD.congr (lowC.read (by omega) (by omega) (by omega))
              fun a h1 h2 ↦ keepC.read (by omega) (by omega) (by omega)
            cache := repC, capD := hD, capC := hC, inv := by simp [PState.empty] }, ?_, ?_, rfl⟩
  · exact (lowC.read (by omega) (by omega) (by omega)).trans
      ((lowD.read (by omega) (by omega) (by omega)).trans (by hread))
  all_goals
    intro i fi li ui
    rw [lowC.read fi (by omega) (by omega), lowD.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

public theorem internPair38_realFree (L : DictLayout38) : (internPair38 L).RealFree = true := rfl
public theorem kids38_realFree (L : DictLayout38) : (kids38 L).RealFree = true := rfl
public theorem orCacheLook38_realFree (L : DictLayout38) :
    (orCacheLook38 L).RealFree = true := rfl
public theorem orCacheAdd38_realFree (L : DictLayout38) : (orCacheAdd38 L).RealFree = true := rfl
public theorem dictInit38_realFree (L : DictLayout38) : (dictInit38 L).RealFree = true := rfl

public theorem internPair38_safe {w : ℕ} {L : DictLayout38} (U : Catalogue w) (ok : L.OK w)
    {m : Mem w} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) {h k l r : ℕ}
    (hk : InRange L.b (h, k, l, r)) (capD : cD + 4 * L.b ≤ L.capD)
    (capI : st.fresh + 1 < L.capI)
    (c1 : Holds m L.Cd h) (c2 : Holds m (L.Cd + 1) k) (c3 : Holds m (L.Cd + 2) l)
    (c4 : Holds m (L.Cd + 3) r) : SafeAtG U (internPair38 L) m :=
  SafeAtG.of_realFree_memSpec (internPair38_realFree L)
    (internPair38_spec ok rep hk capD capI c1 c2 c3 c4)

public theorem kids38_safe {w : ℕ} {L : DictLayout38} (U : Catalogue w) (ok : L.OK w)
    {m : Mem w} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (wf : WF st.dict st.fresh) {h k a : ℕ}
    (ha : a = 0 ∨ ∃ e ∈ st.dict, e.h = h ∧ e.k = k ∧ e.id = a)
    (aCell : Holds m (L.X + 3) a) : SafeAtG U (kids38 L) m :=
  SafeAtG.of_realFree_memSpec (kids38_realFree L) (kids38_spec ok rep wf ha aCell)

public theorem orCacheLook38_safe {w : ℕ} {L : DictLayout38} (U : Catalogue w) (ok : L.OK w)
    {m : Mem w} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (capC : cC + 4 * L.b ≤ L.capC) {h k a b : ℕ} (hk : InRange L.b (h, k, a, b))
    (c1 : Holds m L.Cc h) (c2 : Holds m (L.Cc + 1) k) (c3 : Holds m (L.Cc + 2) a)
    (c4 : Holds m (L.Cc + 3) b) : SafeAtG U (orCacheLook38 L) m :=
  SafeAtG.of_realFree_memSpec (orCacheLook38_realFree L)
    (orCacheLook38_spec ok rep capC hk c1 c2 c3 c4)

public theorem orCacheAdd38_safe {w : ℕ} {L : DictLayout38} (U : Catalogue w) (ok : L.OK w)
    {m : Mem w} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (capC : cC + 4 * L.b ≤ L.capC) {h k a b u : ℕ} (hk : InRange L.b (h, k, a, b))
    (hu : u < 2 ^ w) (c1 : Holds m L.Cc h) (c2 : Holds m (L.Cc + 1) k)
    (c3 : Holds m (L.Cc + 2) a) (c4 : Holds m (L.Cc + 3) b) (c5 : Holds m (L.Cc + 4) u) :
    SafeAtG U (orCacheAdd38 L) m :=
  SafeAtG.of_realFree_memSpec (orCacheAdd38_realFree L)
    (orCacheAdd38_spec ok rep capC hk hu c1 c2 c3 c4 c5)

@[expose] public def demoL : DictLayout38 :=
  { b := 2, X := 0, Cd := 8, Cc := 26, Bd := 43, capD := 30, Bc := 163, capC := 30, inv := 283,
    capI := 4 }

public theorem demoL_ok {w : ℕ} (hw : 9 ≤ w) : demoL.OK w := by
  have big : 512 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 9 ≤ 2 ^ w)
  exact ⟨by simp [demoL], by simp [demoL], by simp [demoL], by simp [demoL], by simp [demoL],
    by simp [demoL]; omega, by simp [demoL]; omega, by simp [demoL]⟩

@[expose] public def demoSt1 : PState := ⟨[⟨1, 0, 1, 0, 1⟩], [], 2⟩

public theorem demo_intern1 : internPair 1 0 1 0 PState.empty = (1, demoSt1) := rfl
public theorem demo_intern2 : internPair 1 0 1 0 demoSt1 = (1, demoSt1) := rfl
public theorem demo_kids : kids demoSt1.dict 1 0 1 = (1, 0) := by decide
public theorem demo_look1 : cLook 1 0 1 1 demoSt1.cache = none := by decide
public theorem demo_look2 : cLook 1 0 1 1 (addCache 1 0 1 1 0 demoSt1).cache = some 0 := by decide

public theorem demo_wf : WF demoSt1.dict demoSt1.fresh :=
  ⟨by decide, by simp [demoSt1], by simp [demoSt1], by simp [demoSt1]⟩

@[expose] public def dictDemo : Stmt :=
  (.seq (dictInit38 demoL)
  (.seq (storeConstCell 1 8)
  (.seq (storeConstCell 0 9)
  (.seq (storeConstCell 1 10)
  (.seq (storeConstCell 0 11)
  (.seq (internPair38 demoL)
  (.seq (copyWordCell 14 7)
  (.seq (internPair38 demoL)
  (.seq (storeConstCell 1 3)
  (.seq (kids38 demoL)
  (.seq (storeConstCell 1 26)
  (.seq (storeConstCell 0 27)
  (.seq (storeConstCell 1 28)
  (.seq (storeConstCell 1 29)
  (.seq (orCacheLook38 demoL)
  (.seq (copyWordCell 31 25)
  (.seq (storeConstCell 0 30)
  (.seq (orCacheAdd38 demoL)
  (orCacheLook38 demoL)))))))))))))))))))

local macro "dn" : tactic => `(tactic| first
  | omega
  | (simp [demoL, PState.empty, demoSt1, InRange] <;> omega)
  | simp [demoL, PState.empty, demoSt1, InRange])

local macro "dcongr " R:term:max : tactic => `(tactic| (
  refine ($R).congr (by assumption) fun a ha ho ↦ ?_
  simp only [Owned38, demoL] at ho
  rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other]))

public theorem dictDemo_spec {w : ℕ} (hw : 9 ≤ w) (m : Mem w) :
    MemSpec dictDemo m fun _ m' ↦ Holds m' 7 1 ∧ Holds m' 14 1 ∧ Holds m' 4 1 ∧
      Holds m' 5 0 ∧ Holds m' 25 0 ∧ Holds m' 31 1 ∧ Holds m' 32 0 := by
  have big : 512 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 9 ≤ 2 ^ w)
  have ok := demoL_ok hw
  unfold dictDemo
  refine MemSpec.bind (dictInit38_spec ok (by dn) (by dn) (by dn)) ?_
  rintro c0 m0 ⟨R0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec

  refine MemSpec.bind (internPair38_spec (h := 1) (k := 0) (l := 1) (r := 0) ok (by dcongr R0)
    (by dn) (by dn) (by dn) (by show Holds _ 8 1; hread) (by show Holds _ 9 0; hread)
    (by show Holds _ 10 1; hread) (by show Holds _ 11 0; hread)) ?_
  rintro c1 m1 ⟨cD1, o1, R1, -, hi1, -, sB1, -, -, -, -⟩
  rw [demo_intern1] at o1 R1
  have o1' : Holds m1 14 1 := o1
  have R1' : DictRep38 demoL m1 demoSt1 cD1 1 := R1
  have hi1' : cD1 ≤ 9 := by simpa [demoL] using hi1
  have k8 : Holds m1 8 1 := (sB1.read (by omega) (by dn) (by dn)).trans (by hread)
  have k9 : Holds m1 9 0 := (sB1.read (by omega) (by dn) (by dn)).trans (by hread)
  have k10 : Holds m1 10 1 := (sB1.read (by omega) (by dn) (by dn)).trans (by hread)
  have k11 : Holds m1 11 0 := (sB1.read (by omega) (by dn) (by dn)).trans (by hread)
  mstep copyWordCell_spec (v := BitVec.ofNat w 1) o1'

  refine MemSpec.bind (internPair38_spec (h := 1) (k := 0) (l := 1) (r := 0) ok (by dcongr R1')
    (by dn) (by dn) (by dn) (by show Holds _ 8 1; hread) (by show Holds _ 9 0; hread)
    (by show Holds _ 10 1; hread) (by show Holds _ 11 0; hread)) ?_
  rintro c2 m2 ⟨cD2, o2, R2, -, -, -, sB2, -, -, -, -⟩
  rw [demo_intern2] at o2 R2
  have c14_2 : Holds m2 14 1 := o2
  have R2' : DictRep38 demoL m2 demoSt1 cD2 1 := R2
  have c7_2 : Holds m2 7 1 := (sB2.read (by omega) (by dn) (by dn)).trans (by hread)

  mstep storeConstCell_spec
  refine MemSpec.bind (kids38_spec (h := 1) (k := 0) (a := 1) ok (by dcongr R2') demo_wf
    (Or.inr ⟨⟨1, 0, 1, 0, 1⟩, by simp [demoSt1], rfl, rfl, rfl⟩)
    (by show Holds _ 3 1; hread)) ?_
  rintro c3 m3 ⟨o3a, o3b, R3, keep3, -⟩
  rw [demo_kids] at o3a o3b
  have c4_3 : Holds m3 4 1 := o3a
  have c5_3 : Holds m3 5 0 := o3b
  have c7_3 : Holds m3 7 1 := (keep3.read (by omega) (by omega) (by dn)).trans (by hread)
  have c14_3 : Holds m3 14 1 := (keep3.read (by omega) (by omega) (by dn)).trans (by hread)

  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (orCacheLook38_spec (h := 1) (k := 0) (a := 1) (b := 1) ok (by dcongr R3)
    (by dn) (by dn) (by show Holds _ 26 1; hread) (by show Holds _ 27 0; hread)
    (by show Holds _ 28 1; hread) (by show Holds _ 29 1; hread)) ?_
  rintro c4 m4 ⟨cC1, f4, -, R4, -, hi4, -, low4, -, -⟩
  rw [demo_look1] at f4
  have f4' : Holds m4 31 0 := f4
  have hi4' : cC1 ≤ 9 := by simpa [demoL] using hi4
  have c4_4 : Holds m4 4 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have c5_4 : Holds m4 5 0 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have c7_4 : Holds m4 7 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have c14_4 : Holds m4 14 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have k26 : Holds m4 26 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have k27 : Holds m4 27 0 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have k28 : Holds m4 28 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  have k29 : Holds m4 29 1 := (low4.read (by omega) (by omega) (by dn)).trans (by hread)
  mstep copyWordCell_spec (v := BitVec.ofNat w 0) f4'
  mstep storeConstCell_spec

  refine MemSpec.bind (orCacheAdd38_spec (h := 1) (k := 0) (a := 1) (b := 1) (u := 0) ok
    (by dcongr R4) (by dn) (by dn) (by omega) (by show Holds _ 26 1; hread)
    (by show Holds _ 27 0; hread) (by show Holds _ 28 1; hread) (by show Holds _ 29 1; hread)
    (by show Holds _ 30 0; hread)) ?_
  rintro c5 m5 ⟨cC2, R5, -, hi5, -, low5, -, -⟩
  have hi5' : cC2 ≤ 17 := by simp [demoL] at hi5; omega
  have c4_5 : Holds m5 4 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have c5_5 : Holds m5 5 0 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have c7_5 : Holds m5 7 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have c14_5 : Holds m5 14 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have c25_5 : Holds m5 25 0 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have j26 : Holds m5 26 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have j27 : Holds m5 27 0 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have j28 : Holds m5 28 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)
  have j29 : Holds m5 29 1 := (low5.read (by omega) (by omega) (by dn)).trans (by hread)

  refine MemSpec.mono (orCacheLook38_spec (h := 1) (k := 0) (a := 1) (b := 1) ok R5
    (by dn) (by dn) j26 j27 j28 j29) ?_
  rintro c6 m6 ⟨cC3, f6, g6, -, -, -, -, low6, -, -⟩
  rw [demo_look2] at f6 g6
  exact ⟨(low6.read (by omega) (by omega) (by dn)).trans c7_5,
    (low6.read (by omega) (by omega) (by dn)).trans c14_5,
    (low6.read (by omega) (by omega) (by dn)).trans c4_5,
    (low6.read (by omega) (by omega) (by dn)).trans c5_5,
    (low6.read (by omega) (by omega) (by dn)).trans c25_5, f6, g6⟩

#print axioms trieWalk_spec
#print axioms trieLook_spec
#print axioms trieSet_spec
#print axioms internPair38_spec
#print axioms kids38_spec
#print axioms dictMap_cons
#print axioms DictRep38.congr
#print axioms orCacheLook38_spec
#print axioms orCacheAdd38_spec
#print axioms dictInit38_spec
#print axioms internPair38_safe
#print axioms kids38_safe
#print axioms orCacheLook38_safe
#print axioms orCacheAdd38_safe
#print axioms dictDemo_spec

end BeyondImp038Dict
