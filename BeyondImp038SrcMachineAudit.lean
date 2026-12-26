module

public import BeyondImp038StepMachineAudit
public import BeyondImp038DenseOpAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038SrcMachine
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
  BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038DenseOp

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

@[expose] public def EvLt (e f : ℕ × ℕ) : Prop := e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 < f.2)

@[expose] public def flipAt (v : ℕ → Bool) (r : ℕ) : ℕ → Bool :=
  fun i ↦ if i = r then !v i else v i

@[expose] public def togL (v : ℕ → Bool) (rows : List ℕ) : ℕ → Bool := rows.foldl flipAt v

@[expose] public def bLen (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => if e.1 = p then bLen p es + 1 else 0

public theorem togL_append (v : ℕ → Bool) (rows : List ℕ) (r : ℕ) :
    togL v (rows ++ [r]) = flipAt (togL v rows) r := by
  simp [togL, List.foldl_append]

theorem parity_succ (b : Bool) (c : ℕ) :
    (!b ^^ decide (c % 2 = 1)) = (b ^^ decide ((c + 1) % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have : (c + 1) % 2 = 1 := by omega
    rw [h, this]; cases b <;> rfl
  · have : (c + 1) % 2 = 0 := by omega
    rw [h, this]; cases b <;> rfl

theorem parity_add (a c : ℕ) :
    ((a + c) % 2 == 1) = ((a % 2 == 1) ^^ decide (c % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one c with h' | h'
  · have : (a + c) % 2 = 0 := by omega
    rw [h, h', this]; rfl
  · have : (a + c) % 2 = 1 := by omega
    rw [h, h', this]; rfl
  · have : (a + c) % 2 = 1 := by omega
    rw [h, h', this]; rfl
  · have : (a + c) % 2 = 0 := by omega
    rw [h, h', this]; rfl

theorem togL_count : ∀ (rows : List ℕ) (v : ℕ → Bool) (i : ℕ),
    togL v rows i = (v i ^^ decide (rows.count i % 2 = 1))
  | [], v, i => by simp [togL]
  | r :: rs, v, i => by
    have ih := togL_count rs (flipAt v r) i
    have e : togL v (r :: rs) = togL (flipAt v r) rs := rfl
    rw [e, ih, List.count_cons]
    by_cases h : i = r
    · subst h
      have : flipAt v i i = !v i := by simp [flipAt]
      rw [this, parity_succ]
      simp
    · have h' : (r == i) = false := beq_false_of_ne fun e ↦ h e.symm
      have : flipAt v r i = v i := by simp [flipAt, h]
      rw [this, h']
      rfl

theorem evRows_count (ev : List (ℕ × ℕ)) (p i : ℕ) :
    (evRows ev p).count i = ev.countP (fun e ↦ decide (e.1 = p ∧ e.2 = i)) := by
  induction ev with
  | nil => rfl
  | cons e es ih =>
    simp only [evRows, List.filter_cons] at ih ⊢
    by_cases h1 : e.1 = p
    · simp only [h1, decide_true, ite_true, List.map_cons, List.count_cons, ih,
        List.countP_cons, true_and, decide_eq_true_eq]
      by_cases h2 : e.2 = i <;> simp [h2]
    · simp [h1, ih]

theorem countP_succ' (ev : List (ℕ × ℕ)) (s i : ℕ) :
    ev.countP (fun e ↦ decide (e.1 < s + 1 ∧ e.2 = i)) =
      ev.countP (fun e ↦ decide (e.1 < s ∧ e.2 = i)) +
        ev.countP (fun e ↦ decide (e.1 = s ∧ e.2 = i)) := by
  induction ev with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

public theorem pre_succ_togL (ev : List (ℕ × ℕ)) (p : ℕ) :
    pre ev (p + 1) = togL (pre ev p) (evRows ev p) := by
  funext i
  rw [togL_count, evRows_count]
  simp only [pre]
  rw [countP_succ', parity_add]

public theorem pre_succ_chg (ev : List (ℕ × ℕ)) (p i : ℕ) (h : pre ev (p + 1) i ≠ pre ev p i) :
    i ∈ evRows ev p := by
  rw [pre_succ_togL, togL_count] at h
  by_contra hn
  rw [List.count_eq_zero_of_not_mem hn] at h
  simp at h

theorem evRows_append (xs ys : List (ℕ × ℕ)) (p : ℕ) :
    evRows (xs ++ ys) p = evRows xs p ++ evRows ys p := by
  simp [evRows, List.filter_append]

theorem getD_drop (xs : List (ℕ × ℕ)) (j i : ℕ) :
    (xs.drop j).getD i (0, 0) = xs.getD (j + i) (0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem take_succ_map (xs : List (ℕ × ℕ)) {i : ℕ} (hi : i < xs.length) :
    (xs.take (i + 1)).map Prod.snd = (xs.take i).map Prod.snd ++ [(xs.getD i (0, 0)).2] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.map_singleton]
  congr 3
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem take_succ_mem {xs : List (ℕ × ℕ)} {i : ℕ} (hi : i < xs.length) {e : ℕ × ℕ}
    (he : e ∈ xs.take (i + 1)) : e ∈ xs.take i ∨ e = xs.getD i (0, 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi] at he
  simp only [Option.toList_some, List.mem_append, List.mem_singleton] at he
  rcases he with h | h
  · exact Or.inl h
  · right; rw [h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem bLen_le : ∀ (p : ℕ) (xs : List (ℕ × ℕ)), bLen p xs ≤ xs.length
  | _, [] => le_rfl
  | p, e :: es => by
    have := bLen_le p es
    simp only [bLen, List.length_cons]
    split_ifs <;> omega

theorem le_bLen : ∀ (p : ℕ) (xs : List (ℕ × ℕ)) (i : ℕ), i ≤ xs.length →
    (∀ e ∈ xs.take i, e.1 = p) → i ≤ bLen p xs
  | _, [], i, hi, _ => by simp at hi; omega
  | p, e :: es, 0, _, _ => Nat.zero_le _
  | p, e :: es, i + 1, hi, h => by
    have he : e.1 = p := h e (by simp)
    have := le_bLen p es i (by simp at hi; omega) fun x hx ↦ h x (by simp [hx])
    simp only [bLen, he, ite_true]
    omega

theorem eq_bLen : ∀ (p : ℕ) (xs : List (ℕ × ℕ)) (i : ℕ), i ≤ xs.length →
    (∀ e ∈ xs.take i, e.1 = p) → (i = xs.length ∨ (xs.getD i (0, 0)).1 ≠ p) → i = bLen p xs
  | _, [], i, hi, _, _ => by simp at hi; simp [bLen]; omega
  | p, e :: es, 0, _, _, hs => by
    rcases hs with h | h
    · simp at h
    · have : e.1 ≠ p := by simpa using h
      simp [bLen, this]
  | p, e :: es, i + 1, hi, h, hs => by
    have he : e.1 = p := h e (by simp)
    have := eq_bLen p es i (by simp at hi; omega) (fun x hx ↦ h x (by simp [hx]))
      (by simpa using hs)
    simp only [bLen, he, ite_true]
    omega

theorem bLen_take : ∀ (p : ℕ) (xs : List (ℕ × ℕ)), ∀ e ∈ xs.take (bLen p xs), e.1 = p
  | _, [] => by simp
  | p, e :: es => by
    intro x hx
    simp only [bLen] at hx
    split_ifs at hx with he
    · simp only [List.take_succ_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he
      · exact bLen_take p es x hx
    · simp at hx

theorem block_rows {xs : List (ℕ × ℕ)} (hs : xs.Pairwise EvLt) {p n H : ℕ}
    (hp : ∀ e ∈ xs.take n, e.1 = p) (hr : ∀ e ∈ xs, e.2 < 2 ^ H) (hn : n ≤ xs.length) :
    n ≤ 2 ^ H := by
  have hs' : (xs.take n).Pairwise EvLt := hs.sublist (List.take_sublist _ _)
  have hlt : ((xs.take n).map Prod.snd).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hs'.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have h1 := hp a ha
    have h2 := hp b hb
    rcases hab with h | h
    · omega
    · exact h.2
  have nd : ((xs.take n).map Prod.snd).Nodup := hlt.imp (fun h ↦ Nat.ne_of_lt h)
  have sub : ((xs.take n).map Prod.snd) ⊆ List.range (2 ^ H) := by
    intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr'
    exact List.mem_range.2 (hr e (List.mem_of_mem_take he))
  have := (nd.subperm sub).length_le
  simp only [List.length_map, List.length_take, List.length_range] at this
  omega

theorem block_sorted {xs : List (ℕ × ℕ)} (hs : xs.Pairwise EvLt) {p n : ℕ}
    (hp : ∀ e ∈ xs.take n, e.1 = p) : ((xs.take n).map Prod.snd).Pairwise (· ≤ ·) := by
  have hs' : (xs.take n).Pairwise EvLt := hs.sublist (List.take_sublist _ _)
  rw [List.pairwise_map]
  refine hs'.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have h1 := hp a ha
  have h2 := hp b hb
  rcases hab with h | h
  · omega
  · exact h.2.le

theorem block_exit {xs : List (ℕ × ℕ)} (hs : xs.Pairwise EvLt) {p : ℕ}
    (hge : ∀ e ∈ xs, p ≤ e.1) :
    evRows xs p = (xs.take (bLen p xs)).map Prod.snd ∧
      (∀ e ∈ xs.drop (bLen p xs), p + 1 ≤ e.1) ∧
      ∀ q, p + 1 ≤ q → evRows xs q = evRows (xs.drop (bLen p xs)) q := by
  set i := bLen p xs with hi
  have hT := bLen_take p xs
  rw [← hi] at hT
  have hD : ∀ e ∈ xs.drop i, p + 1 ≤ e.1 := by
    cases hd : xs.drop i with
    | nil => simp
    | cons d ds =>
      have hlt : i < xs.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        simp at hd
      have hd0 : xs.getD i (0, 0) = d := by
        have := congrArg List.head? hd
        rw [List.head?_drop] at this
        simp [List.getD_eq_getElem?_getD, this]
      have hne : d.1 ≠ p := by
        have := eq_bLen p xs i (bLen_le p xs) hT
        rcases (show i = xs.length ∨ (xs.getD i (0, 0)).1 ≠ p from by
          by_contra hc
          push Not at hc
          have := le_bLen p xs (i + 1) (by omega) (fun e he ↦ by
            rcases take_succ_mem hlt he with h | h
            · exact hT e h
            · rw [h]; exact hc.2)
          omega) with h | h
        · omega
        · rwa [hd0] at h
      have hdm : d ∈ xs := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
      have hdp : p + 1 ≤ d.1 := by have := hge d hdm; omega
      have hpw : (d :: ds).Pairwise EvLt := hd ▸ hs.sublist (List.drop_sublist _ _)
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hdp
      · have := (List.pairwise_cons.1 hpw).1 e he
        rcases this with h | h <;> omega
  have hsplit : ∀ q, evRows xs q = evRows (xs.take i) q ++ evRows (xs.drop i) q := by
    intro q; rw [← evRows_append, List.take_append_drop]
  have hTq : ∀ q, q ≠ p → evRows (xs.take i) q = [] := by
    intro q hq
    simp only [evRows, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro e he h; exact hq (h ▸ hT e he)
  refine ⟨?_, hD, fun q hq ↦ by rw [hsplit, hTq q (by omega), List.nil_append]⟩
  rw [hsplit]
  have h1 : evRows (xs.take i) p = (xs.take i).map Prod.snd := by
    simp only [evRows]
    rw [List.filter_eq_self.2 fun e he ↦ by simpa using hT e he]
  have h2 : evRows (xs.drop i) p = [] := by
    simp only [evRows, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro e he h; have := hD e he; omega
  rw [h1, h2, List.append_nil]

theorem gAt_snoc_lt (L : List ℕ) (x : ℕ) {t : ℕ} (ht : t < L.length) :
    gAt (L ++ [x]) t = gAt L t := by
  simp [gAt, List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem gAt_snoc_eq (L : List ℕ) (x : ℕ) : gAt (L ++ [x]) L.length = x := by
  simp [gAt, List.getD_eq_getElem?_getD]

theorem getD_mem {xs : List (ℕ × ℕ)} {t : ℕ} (ht : t < xs.length) : xs.getD t (0, 0) ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

theorem eval_eq_ofNat {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (if a = c then 1 else 0))) := by
  by_cases h : a = c
  · subst h; simp [evalWordBinary, comparisonWord]
  · have hne : BitVec.ofNat w a ≠ BitVec.ofNat w c := by
      intro e
      have := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
      exact h this
    simp [evalWordBinary, comparisonWord, hne, h]

@[expose] public def flagS (C : ℕ) : Stmt :=
  .seq (wordOpCells .lt (C + 7) (C + 2) (C + 3))
  (iteCell (C + 7) (storeConstCell 0 (C + 7))
    (.seq (derefWordCell (C + 2) 0 (C + 8)) (wordOpCells .eq (C + 7) (C + 8) (C + 1))))

@[expose] public def evS (C V G : ℕ) : Stmt :=
  .seq (derefWordCell (C + 2) 1 (C + 8))
  (.seq (addConstCell (C + 9) (C + 8) V)
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (storeConstCell 1 (C + 11))
  (.seq (subCells (C + 10) (C + 11) (C + 10))
  (.seq (storeWordDeref (C + 10) (C + 9) 0)
  (.seq (addConstCell (C + 9) (C + 5) G)
  (.seq (storeWordDeref (C + 8) (C + 9) 0)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (addConstCell (C + 2) (C + 2) 2) (flagS C))))))))))

@[expose] public def posS (L : DictLayout38) (W S V G H C I : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 5))
  (.seq (flagS C)
  (.seq (whileCell (C + 7) (evS C V G))
  (.seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5))
  (.seq (copyWordCell (C + 4) (W + 6))
  (.seq (storeConstCell 0 (W + 7))
  (.seq (copyWordCell (C + 5) (W + 8))
  (.seq (internD38 L W S V G)
  (.seq (copyWordCell (W + 2) (C + 4))
  (.seq (derefWordCell (C + 6) 0 (C + 8))
  (.seq (addConstCell (C + 8) (C + 8) I)
  (.seq (storeWordDeref (C + 4) (C + 8) 0)
  (.seq (addConstCell (C + 6) (C + 6) 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1)))))))))))))))

@[expose] public def srcIds38M (L : DictLayout38) (W S V G H C I : ℕ) : Stmt :=
  whileCell C (posS L W S V G H C I)

public theorem flagS_realFree (C : ℕ) : (flagS C).RealFree = true := rfl
public theorem evS_realFree (C V G : ℕ) : (evS C V G).RealFree = true := rfl
public theorem srcIds38M_realFree (L : DictLayout38) (W S V G H C I : ℕ) :
    (srcIds38M L W S V G H C I).RealFree = true := rfl

section Ev
variable {w : ℕ}

public theorem flagS_spec {C pe pend p x : ℕ} {m : Mem w} (fit : C + 12 < 2 ^ w)
    (hpe : pe < 2 ^ w) (hpend : pend < 2 ^ w) (hp : p < 2 ^ w)
    (c1 : Holds m (C + 1) p) (c2 : Holds m (C + 2) pe) (c3 : Holds m (C + 3) pend)
    (hx : pe < pend → Holds m pe x ∧ x < 2 ^ w ∧ pe ≠ C + 7) :
    MemSpec (flagS C) m fun k m' ↦ Holds m' (C + 7) (if pe < pend ∧ x = p then 1 else 0) ∧
      Only (fun a ↦ a = C + 7 ∨ a = C + 8) m m' ∧ k ≤ 24 := by
  unfold flagS
  mstep wordOpCells_spec c2 c3 (eval_lt_ofNat hpe hpend)
  by_cases h : pe < pend
  · obtain ⟨hx1, hx2, hx3⟩ := hx h
    rw [ite_eq_left h]
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by hread)
      (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    mstep derefWordCell_spec (v := BitVec.ofNat w x) (by hread) (by rw [Nat.add_zero]; hread)
    mlast wordOpCells_spec (by hread) (by hread) (eval_eq_ofNat hx2 hp)
    refine ⟨?_, Only.upd (Only.upd (Only.upd (Only.refl _ _) (Or.inl rfl) (by omega))
      (Or.inr rfl) (by omega)) (Or.inl rfl) (by omega), by omega⟩
    by_cases hq : x = p
    · simp only [h, hq, and_self, ite_true]; hread
    · simp only [h, hq, and_false, ite_false]; hread
  · rw [ite_eq_right h]
    refine MemSpec.iteCell_zero (by hread) ?_ (by omega)
    mlast storeConstCell_spec
    refine ⟨?_, Only.upd (Only.upd (Only.refl _ _) (Or.inl rfl) (by omega)) (Or.inl rfl)
      (by omega), by omega⟩
    simp only [h, false_and, ite_false]; hread

@[expose] public def EvWr (V G H C a : ℕ) : Prop :=
  (V ≤ a ∧ a < V + 2 ^ H) ∨ (G ≤ a ∧ a < G + 2 ^ H) ∨ a = C + 2 ∨ a = C + 5 ∨
    (C + 7 ≤ a ∧ a < C + 12)

@[expose] public def EvArr (m : Mem w) (E : ℕ) (ev : List (ℕ × ℕ)) : Prop :=
  ∀ t < ev.length, Holds m (E + 2 * t) (ev.getD t (0, 0)).1 ∧
    Holds m (E + 2 * t + 1) (ev.getD t (0, 0)).2

@[expose] public def flagV (E : ℕ) (ev : List (ℕ × ℕ)) (j p i : ℕ) : ℕ :=
  if E + 2 * (j + i) < E + 2 * ev.length ∧ (ev.getD (j + i) (0, 0)).1 = p then 1 else 0

@[expose] public def EvInv (V G H C E : ℕ) (ev : List (ℕ × ℕ)) (j p : ℕ) (v0 : ℕ → Bool)
    (m0 : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ (ev.drop j).length ∧ (∀ e ∈ (ev.drop j).take i, e.1 = p) ∧
  Holds m (C + 2) (E + 2 * (j + i)) ∧ Holds m (C + 5) i ∧ Holds m (C + 7) (flagV E ev j p i) ∧
  (∀ r < 2 ^ H, Holds m (V + r) (if togL v0 (((ev.drop j).take i).map Prod.snd) r then 1 else 0)) ∧
  (∀ t < i, Holds m (G + t) (gAt (((ev.drop j).take i).map Prod.snd) t)) ∧
  Only (EvWr V G H C) m0 m

public structure EvLay (w V G H C E nE : ℕ) : Prop where
  vg : V + 2 ^ H ≤ G
  gc : G + 2 ^ H ≤ C
  cf : C + 12 < 2 ^ w
  eo : E + 2 * nE ≤ V ∨ C + 12 ≤ E
  ef : E + 2 * nE < 2 ^ w

set_option maxHeartbeats 4000000 in

public theorem evLoop_spec {V G H C E : ℕ} {ev : List (ℕ × ℕ)} {j p : ℕ} {v0 : ℕ → Bool}
    (lay : EvLay w V G H C E ev.length) (hs : (ev.drop j).Pairwise EvLt)
    (hrow : ∀ e ∈ ev, e.2 < 2 ^ H) (hpos : ∀ e ∈ ev, e.1 < 2 ^ w) (hp : p < 2 ^ w)
    {m0 : Mem w} (arr : EvArr m0 E ev) (c1 : Holds m0 (C + 1) p)
    (c3 : Holds m0 (C + 3) (E + 2 * ev.length)) (start : EvInv V G H C E ev j p v0 m0 0 m0) :
    MemSpec (whileCell (C + 7) (evS C V G)) m0 fun k m' ↦
      EvInv V G H C E ev j p v0 m0 (bLen p (ev.drop j)) m' ∧
        k ≤ 90 * bLen p (ev.drop j) + 3 := by
  obtain ⟨vg, gc, cf, eo, ef⟩ := lay
  have hH : 0 < 2 ^ H := Nat.two_pow_pos H
  set xs := ev.drop j with hxs
  have hxl : xs.length = ev.length - j := by rw [hxs, List.length_drop]
  have hdl : (ev.drop j).length = ev.length - j := List.length_drop
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) (EvInv V G H C E ev j p v0 m0)
    (fun i ↦ bLen p xs - i) (fun i ↦ 90 * (bLen p xs - i)) (by omega) ?_ ?_ start) ?_
  · rintro i m ⟨-, -, -, -, h5, -⟩
    exact ⟨_, h5⟩
  · rintro i m v ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ hv hz

    have h5 : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (flagV E ev j p i))) := i5
    rw [hv] at h5
    have hP : E + 2 * (j + i) < E + 2 * ev.length ∧ (ev.getD (j + i) (0, 0)).1 = p := by
      by_contra hc
      simp only [flagV, ite_eq_right hc] at h5
      exact hz (Value.word.inj (Option.some.inj h5))
    have hjl : j + i < ev.length := by omega
    have hil : i < xs.length := by omega
    have hxe : xs.getD i (0, 0) = ev.getD (j + i) (0, 0) := by rw [hxs, getD_drop]
    set e := ev.getD (j + i) (0, 0) with he
    have hT' : ∀ e' ∈ xs.take (i + 1), e'.1 = p := fun e' h' ↦ by
      rcases take_succ_mem hil h' with h | h
      · exact i2 e' h
      · rw [h, hxe]; exact hP.2
    have hb1 : i + 1 ≤ bLen p xs := le_bLen p xs (i + 1) (by omega) hT'
    have hHi : i + 1 ≤ 2 ^ H :=
      block_rows hs hT' (fun e' h' ↦ hrow e' (List.mem_of_mem_drop h')) (by omega)
    have hem : e ∈ ev := getD_mem hjl
    have hr : e.2 < 2 ^ H := hrow e hem
    have hpe : e.1 < 2 ^ w := hpos e hem
    have hEw : ∀ t, t < 2 * ev.length → ¬ EvWr V G H C (E + t) := fun t ht h ↦ by
      unfold EvWr at h; omega
    have eR : Holds m (E + 2 * (j + i) + 1) e.2 :=
      (i8 _ (by omega) (hEw (2 * (j + i) + 1) (by omega))).trans (arr (j + i) hjl).2
    have c1m : Holds m (C + 1) p := (i8 _ (by omega) (by unfold EvWr; omega)).trans c1
    have c3m : Holds m (C + 3) (E + 2 * ev.length) := (i8 _ (by omega) (by unfold EvWr; omega)).trans c3
    have vR := i6 e.2 hr
    set bv : ℕ := if togL v0 ((xs.take i).map Prod.snd) e.2 then 1 else 0 with hbv
    have bv1 : bv ≤ 1 := by rw [hbv]; split <;> omega
    unfold evS
    mstep derefWordCell_spec (v := BitVec.ofNat w e.2) i3 (by hread)
    mstep addConstCell_spec (by hread)
    mstep derefWordCell_spec (v := BitVec.ofNat w bv) (by hread)
      (by rw [show e.2 + V + 0 = V + e.2 by omega]; hread)
    mstep storeConstCell_spec
    mstep subCells_spec (a := 1) (b := bv) (by hread) (by hread)
    mstep storeWordDeref_spec (p := e.2 + V) (by hread) (by hread)
    mstep addConstCell_spec (a := i) (by hread)
    mstep storeWordDeref_spec (p := i + G) (v := BitVec.ofNat w e.2) (by hread) (by hread)
    mstep addConstCell_spec (a := i) (by hread)
    mstep addConstCell_spec (a := E + 2 * (j + i)) (by hread)
    rw [show E + 2 * (j + i) + 2 = E + 2 * (j + (i + 1)) by ring]
    refine MemSpec.mono (flagS_spec (pe := E + 2 * (j + (i + 1))) (pend := E + 2 * ev.length)
      (p := p) (x := (ev.getD (j + (i + 1)) (0, 0)).1) (by omega) (by omega) (by omega) hp
      (by hread) (by hread) (by hread) fun hlt ↦ ?_) ?_
    · have hj1 : j + (i + 1) < ev.length := by omega
      refine ⟨?_, hpos _ (getD_mem hj1), by omega⟩
      have := (i8 _ (by omega) (hEw (2 * (j + (i + 1))) (by omega))).trans (arr _ hj1).1
      hread
    rintro k m' ⟨f1, f2, hk⟩
    have hrows : (xs.take (i + 1)).map Prod.snd = (xs.take i).map Prod.snd ++ [e.2] := by
      rw [take_succ_map xs hil, hxe]
    have hlen : ((xs.take i).map Prod.snd).length = i := by
      simp only [List.length_map, List.length_take]; omega
    refine ⟨i + 1, ⟨by omega, hT', ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
    · refine (f2 (C + 2) (by omega) (by omega)).trans ?_; hread
    · refine (f2 (C + 5) (by omega) (by omega)).trans ?_; hread
    · exact f1
    · intro r hr'
      refine (f2 (V + r) (by omega) (by omega)).trans ?_
      rw [hrows, togL_append]
      by_cases hre : r = e.2
      · have : (1 - bv) = if flipAt (togL v0 ((xs.take i).map Prod.snd)) e.2 r then 1 else 0 := by
          rw [hbv, hre]; simp only [flipAt, ite_true]
          cases togL v0 ((xs.take i).map Prod.snd) e.2 <;> rfl
        rw [← this, show V + r = e.2 + V + 0 by omega]
        hread
      · have : flipAt (togL v0 ((xs.take i).map Prod.snd)) e.2 r =
            togL v0 ((xs.take i).map Prod.snd) r := by simp [flipAt, hre]
        rw [this]
        have := i6 r hr'
        hread
    · intro t ht
      refine (f2 (G + t) (by omega) (by omega)).trans ?_
      rw [hrows]
      by_cases hti : t = i
      · have g1 := gAt_snoc_eq ((xs.take i).map Prod.snd) e.2
        rw [hlen] at g1
        rw [hti, g1, show G + i = i + G + 0 by omega]
        hread
      · rw [gAt_snoc_lt _ _ (by omega)]
        have := i7 t (by omega)
        hread
    · refine i8.trans (Only.trans ?_ (f2.mono fun a h ↦ by unfold EvWr; omega))
      refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd
        (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
        ?_ ?_) ?_ ?_ <;> first | omega | (unfold EvWr; omega)
  · rintro k m' ⟨i, inv, hz, hk⟩
    obtain ⟨i1, i2, -, -, i5, -, -, -⟩ := id inv
    have h5 : m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (flagV E ev j p i))) := i5
    rw [hz] at h5
    have hstop : ¬ (E + 2 * (j + i) < E + 2 * ev.length ∧ (ev.getD (j + i) (0, 0)).1 = p) := by
      intro hc
      simp only [flagV, ite_eq_left hc] at h5
      exact ofNat_word_ne_zero one_pos (by omega) (Value.word.inj (Option.some.inj h5)).symm
    have hb : i = bLen p xs := eq_bLen p xs i i1 i2 (by
      by_cases hl : i = xs.length
      · exact Or.inl hl
      · right
        rw [hxs, getD_drop]
        intro hq; exact hstop ⟨by omega, hq⟩)
    subst hb
    exact ⟨inv, by simp at hk; omega⟩

end Ev

public structure SrcLay38 (w : ℕ) (L : DictLayout38) (V G W S H C : ℕ) : Prop where
  ok : L.OK w
  vg : V + 2 ^ H ≤ G
  gw : G + 2 ^ H ≤ W
  ws : W + 15 ≤ S
  sk : S + 9 * (H + 1) ≤ L.X
  hb : H ≤ L.b
  c1 : L.Cc + 17 ≤ C
  c2 : C + 12 ≤ L.Bd

public theorem SrcLay38.dLay {w : ℕ} {L : DictLayout38} {V G W S H C : ℕ}
    (lay : SrcLay38 w L V G W S H C) {len : ℕ} (hl : len ≤ 2 ^ H) : DLay38 w L W S H V G len :=
  ⟨lay.ok, lay.ws, lay.sk, lay.hb, by have := lay.vg; have := lay.gw; omega,
    by have := lay.gw; omega⟩

section Pos
variable {w : ℕ}

set_option maxHeartbeats 16000000 in

public theorem posS_spec {L : DictLayout38} {V G W S H C E I : ℕ}
    (lay : SrcLay38 w L V G W S H C) {ev evAll : List (ℕ × ℕ)}
    (eo : E + 2 * evAll.length ≤ V ∨ L.inv + 2 * L.capI ≤ E) (ef : E + 2 * evAll.length < 2 ^ w)
    {p j a k c rem O : ℕ} {st : PState} {cD cC Q Qmax : ℕ}
    (capOK : ∀ (Q' n cD' : ℕ) (st' : PState), NsBudget38 L.b Q' cD' cC st' → Q' + 3 * n ≤ Qmax →
      cD' + 12 * L.b * n ≤ L.capD ∧ st'.fresh + 3 * n < L.capI)
    (hs : (evAll.drop j).Pairwise EvLt) (hge : ∀ e ∈ evAll.drop j, p ≤ e.1)
    (hev : evRows ev p = evRows (evAll.drop j) p)
    (hrow : ∀ e ∈ evAll, e.2 < 2 ^ H) (hpos : ∀ e ∈ evAll, e.1 < 2 ^ w) (hp : p + 1 < 2 ^ w)
    (hj : j ≤ evAll.length)
    (oOut : O + k < V ∨ L.inv + 2 * L.capI ≤ O + k) (hok : O + k + 1 < 2 ^ w)
    (iOut : I + c < V ∨ L.inv + 2 * L.capI ≤ I + c) (hic : I + c < 2 ^ w) (hrem : 1 ≤ rem)
    {m : Mem w} (arr : EvArr m E evAll)
    (c0 : Holds m C rem) (c1 : Holds m (C + 1) p) (c2 : Holds m (C + 2) (E + 2 * j))
    (c3 : Holds m (C + 3) (E + 2 * evAll.length)) (c4 : Holds m (C + 4) a)
    (c6 : Holds m (C + 6) (O + k)) (oc : Holds m (O + k) c)
    (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (ha : Rep st.dict H 0 a (blk (pre ev p) H 0))
    (bud : NsBudget38 L.b Q cD cC st)
    (hQ : Q + 3 * (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).cnt ≤ Qmax)
    (vC : ∀ r < 2 ^ H, Holds m (V + r) (if pre ev p r then 1 else 0)) :
    MemSpec (posS L W S V G H C I) m fun k' m' ↦ ∃ cD',
      Holds m' C (rem - 1) ∧ Holds m' (C + 1) (p + 1) ∧
      Holds m' (C + 2) (E + 2 * (j + bLen p (evAll.drop j))) ∧
      Holds m' (C + 3) (E + 2 * evAll.length) ∧
      Holds m' (C + 4) (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).out ∧
      Holds m' (C + 6) (O + k + 1) ∧
      Holds m' (I + c) (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).out ∧
      DictRep38 L m' (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).st cD' cC ∧
      NsBudget38 L.b (Q + 3 * (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).cnt) cD' cC
        (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).st ∧
      (∀ r < 2 ^ H, Holds m' (V + r) (if pre ev (p + 1) r then 1 else 0)) ∧
      Only (fun x ↦ WrD38 L V x ∨ (C ≤ x ∧ x < C + 12) ∨ x = I + c) m m' ∧
      k' ≤ 166 + 90 * bLen p (evAll.drop j) +
        (1044 * L.b + 900) * (internD (pre ev (p + 1)) (evRows ev p) H 0 a st).cnt +
        40 * (H * bLen p (evAll.drop j)) := by
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, cc1, cc2⟩ := lay
  have hH : 0 < 2 ^ H := Nat.two_pow_pos H
  have hHw : H < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b); have := pow_fit okk; omega
  set xs := evAll.drop j with hxs
  set b := bLen p xs with hbdef
  have hdl : xs.length = evAll.length - j := List.length_drop
  have hbl : b ≤ xs.length := bLen_le p xs
  obtain ⟨ex1, -, -⟩ := block_exit hs hge
  rw [← hbdef] at ex1
  have hrows : evRows ev p = (xs.take b).map Prod.snd := hev.trans ex1
  have hT : ∀ e ∈ xs.take b, e.1 = p := bLen_take p xs
  have hbH : b ≤ 2 ^ H :=
    block_rows hs hT (fun e h ↦ hrow e (List.mem_of_mem_drop h)) hbl
  have hlen : (evRows ev p).length = b := by
    rw [hrows]; simp only [List.length_map, List.length_take]; omega
  have gB : ∀ y ∈ evRows ev p, y < 2 ^ H := by
    intro y hy
    rw [hrows] at hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact hrow e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  have hsrt : (evRows ev p).Pairwise (· ≤ ·) := by rw [hrows]; exact block_sorted hs hT
  have hR := rangeOK_root gB
  rw [hlen] at hR
  set R := internD (pre ev (p + 1)) (evRows ev p) H 0 a st with hRdef
  obtain ⟨capD, capI⟩ := capOK Q R.cnt cD st bud hQ
  have hEw : ∀ t, t < 2 * evAll.length → ¬ EvWr V G H C (E + t) := fun t ht h ↦ by
    unfold EvWr at h; omega
  unfold posS

  mstep storeConstCell_spec
  refine MemSpec.bind (flagS_spec (pe := E + 2 * (j + 0)) (pend := E + 2 * evAll.length) (p := p)
    (x := (evAll.getD (j + 0) (0, 0)).1) (by omega) (by omega) (by omega) (by omega)
    (by hread) (by rw [Nat.add_zero]; hread) (by hread) fun hlt ↦ ?_) ?_
  · have hj0 : j + 0 < evAll.length := by omega
    refine ⟨?_, hpos _ (getD_mem hj0), by omega⟩
    have := (arr (j + 0) hj0).1
    hread
  rintro k1 m2 ⟨fl1, fl2, hk1⟩

  have rd2 : ∀ x, x < 2 ^ w → x ≠ C + 5 → x ≠ C + 7 → x ≠ C + 8 →
      m2 (BitVec.ofNat w x) = m (BitVec.ofNat w x) := fun x fx n5 n7 n8 ↦ by
    rw [fl2 x fx (by omega)]; simp (disch := omega) only [cellUpdate_other]
  have arr2 : EvArr m2 E evAll := fun t ht ↦
    ⟨(rd2 _ (by omega) (by omega) (by omega) (by omega)).trans (arr t ht).1,
      (rd2 _ (by omega) (by omega) (by omega) (by omega)).trans (arr t ht).2⟩
  have st2 : EvInv V G H C E evAll j p (pre ev p) m2 0 m2 := by
    refine ⟨Nat.zero_le _, by simp, ?_, ?_, ?_, ?_, fun t ht ↦ absurd ht (Nat.not_lt_zero _),
      Only.refl _ _⟩
    · rw [Nat.add_zero]; exact (rd2 _ (by omega) (by omega) (by omega) (by omega)).trans c2
    · refine (fl2 (C + 5) (by omega) (by omega)).trans ?_; hread
    · exact fl1
    · intro r hr
      simp only [List.take_zero, List.map_nil, togL, List.foldl_nil]
      exact (rd2 _ (by omega) (by omega) (by omega) (by omega)).trans (vC r hr)
  refine MemSpec.bind (evLoop_spec (j := j) (p := p) ⟨vg, by omega, by omega, by omega, ef⟩ hs hrow
    hpos (by omega) arr2 ((rd2 _ (by omega) (by omega) (by omega) (by omega)).trans c1)
    ((rd2 _ (by omega) (by omega) (by omega) (by omega)).trans c3) st2) ?_
  rintro k2 m3 ⟨⟨-, -, e2, e5, -, e6, e7, e8⟩, hk2⟩
  rw [← hxs, ← hbdef] at e2 e5 e6 e7 hk2
  have rd3 : ∀ x, x < 2 ^ w → ¬ EvWr V G H C x → x ≠ C + 5 →
      m3 (BitVec.ofNat w x) = m (BitVec.ofNat w x) := fun x fx n1 n5 ↦ by
    rw [e8 x fx n1]
    exact rd2 x fx n5 (fun h ↦ n1 (by unfold EvWr; omega)) (fun h ↦ n1 (by unfold EvWr; omega))
  have vC3 : ∀ r < 2 ^ H, Holds m3 (V + r) (if pre ev (p + 1) r then 1 else 0) := by
    intro r hr
    rw [pre_succ_togL, hrows]
    exact e6 r hr
  have gC3 : ∀ t < b, Holds m3 (G + t) (gAt (evRows ev p) t) := by
    intro t ht; rw [hrows]; exact e7 t ht
  have a3 : Holds m3 (C + 4) a := (rd3 _ (by omega) (by unfold EvWr; omega) (by omega)).trans c4

  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (v := BitVec.ofNat w a) (by hread)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (v := BitVec.ofNat w b) (by hread)
  have O4 : Only (fun x ↦ EvWr V G H C x ∨ x = C + 5 ∨ (W + 4 ≤ x ∧ x < W + 9)) m
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m3 (W + 4)
        (.word (BitVec.ofNat w H))) (W + 5) (.word (BitVec.ofNat w 0))) (W + 6)
        (.word (BitVec.ofNat w a))) (W + 7) (.word (BitVec.ofNat w 0))) (W + 8)
        (.word (BitVec.ofNat w b))) := by
    refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd ?_ ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
    · intro x fx hx
      exact rd3 x fx (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr (Or.inl h)))
    all_goals omega
  refine MemSpec.bind (internD38_spec (lay'.dLay hbH) (rep.congr okk fun x fx ho ↦ ?_) wf
    (h := H) (k := 0) (a := a) (lo := 0) (hi := b) ⟨le_rfl, by simp⟩ ha hsrt hlen hR gB
    (fun r hr ↦ by have := vC3 r hr; hread) (fun t ht ↦ by have := gC3 t ht; hread) capD capI
    (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  · refine O4 x fx fun h ↦ ?_
    unfold Owned38 at ho
    unfold EvWr at h
    omega
  rintro k3 m5 ⟨cD', out5, rep5, -, hD5, O5, hk3⟩
  have rd5 : ∀ x, x < 2 ^ w → ¬ WrD38 L W x → ¬ EvWr V G H C x → x ≠ C + 5 →
      ¬ (W + 4 ≤ x ∧ x < W + 9) → m5 (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x fx n1 n2 n3 n4 ↦ by
      rw [O5 x fx n1]
      exact O4 x fx fun h ↦ by rcases h with h | h | h; exacts [n2 h, n3 h, n4 h]
  have nW : ∀ x, x < V ∨ L.inv + 2 * L.capI ≤ x → ¬ WrD38 L W x := fun x hx h ↦ by
    unfold WrD38 at h; omega
  have nWC : ∀ x, C ≤ x → x < C + 12 → ¬ WrD38 L W x := fun x h1 h2 h ↦ by
    unfold WrD38 at h; omega
  have oc5 : Holds m5 (O + k) c :=
    (rd5 _ (by omega) (nW _ oOut) (by unfold EvWr; omega) (by omega) (by omega)).trans oc
  have c65 : Holds m5 (C + 6) (O + k) :=
    (rd5 _ (by omega) (nWC _ (by omega) (by omega)) (by unfold EvWr; omega) (by omega)
      (by omega)).trans c6
  have c15 : Holds m5 (C + 1) p :=
    (rd5 _ (by omega) (nWC _ (by omega) (by omega)) (by unfold EvWr; omega) (by omega)
      (by omega)).trans c1
  have c05 : Holds m5 C rem :=
    (rd5 _ (by omega) (nWC _ (by omega) (by omega)) (by unfold EvWr; omega) (by omega)
      (by omega)).trans c0
  have c35 : Holds m5 (C + 3) (E + 2 * evAll.length) :=
    (rd5 _ (by omega) (nWC _ (by omega) (by omega)) (by unfold EvWr; omega) (by omega)
      (by omega)).trans c3
  have c25 : Holds m5 (C + 2) (E + 2 * (j + b)) :=
    (O5 _ (by omega) (nWC _ (by omega) (by omega))).trans (by hread)
  have vC5 : ∀ r < 2 ^ H, Holds m5 (V + r) (if pre ev (p + 1) r then 1 else 0) := by
    intro r hr
    have := vC3 r hr
    refine (O5 _ (by omega) fun h ↦ ?_).trans (by hread)
    unfold WrD38 at h; omega

  mstep copyWordCell_spec (v := BitVec.ofNat w R.out) out5
  mstep derefWordCell_spec (v := BitVec.ofNat w c) (by hread) (by rw [Nat.add_zero]; hread)
  mstep addConstCell_spec (a := c) (by hread)
  mstep storeWordDeref_spec (p := c + I) (v := BitVec.ofNat w R.out) (by hread) (by hread)
  mstep addConstCell_spec (a := O + k) (by hread)
  mstep addConstCell_spec (a := p) (by hread)
  mlast subConstCell_spec (a := rem) (by hread)
  have hIc : c + I + 0 = I + c := by omega
  rw [hIc]
  refine ⟨cD', by hread, by hread, by hread, by hread, by hread, by hread, by hread, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine dictRep38_congrNs okk rep5 fun x fx ho ↦ ?_
    unfold OwnedNs38 at ho
    simp (disch := omega) only [cellUpdate_other]
  · obtain ⟨d1, d2, d3⟩ := bud
    have fr := internD_fresh_le (pre ev (p + 1)) (evRows ev p) H 0 a st
    rw [← hRdef] at fr
    have e1 : 12 * L.b * R.cnt = 12 * (L.b * R.cnt) := by ring
    have e2 : 4 * L.b * Q = 4 * (L.b * Q) := by ring
    have e3 : 4 * L.b * (Q + 3 * R.cnt) = 4 * (L.b * Q) + 12 * (L.b * R.cnt) := by ring
    have e4 : 8 * L.b * Q = 8 * (L.b * Q) := by ring
    have e5 : 8 * L.b * (Q + 3 * R.cnt) = 8 * (L.b * Q) + 24 * (L.b * R.cnt) := by ring
    rw [e1] at hD5
    rw [e2] at d1
    rw [e4] at d2
    refine ⟨by rw [e3]; omega, by rw [e5]; omega, by omega⟩
  · intro r hr
    have := vC5 r hr
    hread
  · refine (Only.trans (O4.mono fun x h ↦ ?_) (O5.mono fun x h ↦ ?_)).trans ?_
    · unfold WrD38
      unfold EvWr at h
      omega
    · left
      unfold WrD38 at h ⊢
      omega
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _)
        ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> omega
  · rw [← hRdef] at hk3
    simp only [Nat.sub_zero] at hk3
    omega

end Pos

public structure SrcIO38 (w : ℕ) (L : DictLayout38) (V E O I N nE : ℕ) : Prop where
  e : E + 2 * nE ≤ V ∨ L.inv + 2 * L.capI ≤ E
  o : O + N ≤ V ∨ L.inv + 2 * L.capI ≤ O
  i : I + N ≤ V ∨ L.inv + 2 * L.capI ≤ I
  ef : E + 2 * nE < 2 ^ w
  of : O + N < 2 ^ w
  iF : I + N < 2 ^ w
  ie : I + N ≤ E ∨ E + 2 * nE ≤ I
  io : I + N ≤ O ∨ O + N ≤ I

@[expose] public def SrcWr38 (L : DictLayout38) (V C I N a : ℕ) : Prop :=
  WrD38 L V a ∨ (C ≤ a ∧ a < C + 12) ∨ (I ≤ a ∧ a < I + N)

@[expose] public def OrdArr {w : ℕ} (m : Mem w) (O : ℕ) (cs : List ℕ) : Prop :=
  ∀ k < cs.length, Holds m (O + k) (cs.getD k 0)

public structure SrcG where
  k : ℕ
  j : ℕ
  a : ℕ
  st : PState
  ids : List (ℕ × ℕ)
  cnt : ℕ
  cD : ℕ

public structure SrcInv {w : ℕ} (L : DictLayout38) (V C E O I H : ℕ) (ev evAll : List (ℕ × ℕ))
    (s : ℕ) (cs : List ℕ) (a0 : ℕ) (st0 : PState) (cC Q0 : ℕ) (m0 : Mem w) (g : SrcG)
    (m : Mem w) : Prop where
  hk : g.k ≤ cs.length
  hj : g.j ≤ evAll.length
  rem : Holds m C (cs.length - g.k)
  pos : Holds m (C + 1) (s + g.k)
  ptr : Holds m (C + 2) (E + 2 * g.j)
  pend : Holds m (C + 3) (E + 2 * evAll.length)
  root : Holds m (C + 4) g.a
  optr : Holds m (C + 6) (O + g.k)
  rep : DictRep38 L m g.st g.cD cC
  wf : WF g.st.dict g.st.fresh
  ra : Rep g.st.dict H 0 g.a (blk (pre ev (s + g.k)) H 0)
  ext : Ext st0 g.st
  cache : g.st.cache = st0.cache
  bud : NsBudget38 L.b (Q0 + 3 * g.cnt) g.cD cC g.st
  col : ∀ r < 2 ^ H, Holds m (V + r) (if pre ev (s + g.k) r then 1 else 0)
  ge : ∀ e ∈ evAll.drop g.j, s + g.k ≤ e.1
  evr : ∀ q, s + g.k ≤ q → evRows ev q = evRows (evAll.drop g.j) q
  dec : srcIds38 H ev s cs a0 st0 =
    (g.ids ++ (srcIds38 H ev (s + g.k) (cs.drop g.k) g.a g.st).1,
      (srcIds38 H ev (s + g.k) (cs.drop g.k) g.a g.st).2.1,
      g.cnt + (srcIds38 H ev (s + g.k) (cs.drop g.k) g.a g.st).2.2)
  keys : g.ids.map Prod.fst = cs.take g.k
  out : ∀ c ∈ cs.take g.k, Holds m (I + c) (look38 g.ids c)
  fr : Only (SrcWr38 L V C I cs.length) m0 m

theorem look38_append_left {l : List (ℕ × ℕ)} (l' : List (ℕ × ℕ)) {c : ℕ}
    (hc : c ∈ l.map Prod.fst) : look38 (l ++ l') c = look38 l c := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : c = k
    · subst hk; simp [look38, List.lookup]
    · have hk' : (c == k) = false := beq_false_of_ne hk
      have := ih (by simpa [hk] using hc)
      simpa [look38, List.lookup, hk'] using this

theorem look38_snoc {l : List (ℕ × ℕ)} {c r : ℕ} (hc : c ∉ l.map Prod.fst) :
    look38 (l ++ [(c, r)]) c = r := by
  induction l with
  | nil => simp [look38]
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    have hk : c ≠ k := fun h ↦ hc (by simp [h])
    have hk' : (c == k) = false := beq_false_of_ne hk
    have := ih (fun h ↦ hc (by simp [h]))
    simpa [look38, List.lookup, hk'] using this

theorem srcIds38_nil (H : ℕ) (ev : List (ℕ × ℕ)) (s a : ℕ) (st : PState) :
    srcIds38 H ev s [] a st = ([], st, 0) := rfl

theorem srcIds38_cons (H : ℕ) (ev : List (ℕ × ℕ)) (s c : ℕ) (cs : List ℕ) (a : ℕ) (st : PState) :
    srcIds38 H ev s (c :: cs) a st =
      ((c, (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).out) ::
        (srcIds38 H ev (s + 1) cs (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).out
          (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).st).1,
       (srcIds38 H ev (s + 1) cs (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).out
          (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).st).2.1,
       (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).cnt +
        (srcIds38 H ev (s + 1) cs (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).out
          (internD (pre ev (s + 1)) (evRows ev s) H 0 a st).st).2.2) := rfl

theorem holds_zero {w : ℕ} {m : Mem w} {a x : ℕ} (h : Holds m a x)
    (hz : m (BitVec.ofNat w a) = some (.word 0)) (hx : x < 2 ^ w) : x = 0 := by
  unfold Holds at h
  rw [hz] at h
  have := congrArg BitVec.toNat (Value.word.inj (Option.some.inj h))
  simp [Nat.mod_eq_of_lt hx] at this
  omega

section Loop
variable {w : ℕ}

set_option maxHeartbeats 16000000 in

public theorem srcIds38M_spec {L : DictLayout38} {V G W S H C E O I : ℕ}
    (lay : SrcLay38 w L V G W S H C) {ev evAll : List (ℕ × ℕ)} {s : ℕ} {cs : List ℕ}
    (io : SrcIO38 w L V E O I cs.length evAll.length)
    (hs : evAll.Pairwise EvLt) (hge : ∀ e ∈ evAll, s ≤ e.1)
    (hev : ∀ q, s ≤ q → evRows ev q = evRows evAll q)
    (hrow : ∀ e ∈ evAll, e.2 < 2 ^ H) (hpos : ∀ e ∈ evAll, e.1 < 2 ^ w)
    (hsN : s + cs.length < 2 ^ w) (nd : cs.Nodup) (hcs : ∀ c ∈ cs, c < cs.length)
    {a0 : ℕ} {st0 : PState} {cD cC Q0 Qmax : ℕ}
    (capOK : ∀ (Q' n cD' : ℕ) (st' : PState), NsBudget38 L.b Q' cD' cC st' → Q' + 3 * n ≤ Qmax →
      cD' + 12 * L.b * n ≤ L.capD ∧ st'.fresh + 3 * n < L.capI)
    {m : Mem w} (arr : EvArr m E evAll) (ord : OrdArr m O cs)
    (c0 : Holds m C cs.length) (c1 : Holds m (C + 1) s) (c2 : Holds m (C + 2) E)
    (c3 : Holds m (C + 3) (E + 2 * evAll.length)) (c4 : Holds m (C + 4) a0)
    (c6 : Holds m (C + 6) O)
    (rep : DictRep38 L m st0 cD cC) (wf : WF st0.dict st0.fresh)
    (ha : Rep st0.dict H 0 a0 (blk (pre ev s) H 0)) (bud : NsBudget38 L.b Q0 cD cC st0)
    (hQ : Q0 + 3 * (srcIds38 H ev s cs a0 st0).2.2 ≤ Qmax)
    (vC : ∀ r < 2 ^ H, Holds m (V + r) (if pre ev s r then 1 else 0)) :
    MemSpec (srcIds38M L W S V G H C I) m fun k m' ↦ ∃ cD' a',
      (∀ c ∈ cs, Holds m' (I + c) (look38 (srcIds38 H ev s cs a0 st0).1 c)) ∧
      DictRep38 L m' (srcIds38 H ev s cs a0 st0).2.1 cD' cC ∧
      NsBudget38 L.b (Q0 + 3 * (srcIds38 H ev s cs a0 st0).2.2) cD' cC
        (srcIds38 H ev s cs a0 st0).2.1 ∧
      WF (srcIds38 H ev s cs a0 st0).2.1.dict (srcIds38 H ev s cs a0 st0).2.1.fresh ∧
      Ext st0 (srcIds38 H ev s cs a0 st0).2.1 ∧
      (srcIds38 H ev s cs a0 st0).2.1.cache = st0.cache ∧
      Holds m' (C + 4) a' ∧
      Rep (srcIds38 H ev s cs a0 st0).2.1.dict H 0 a' (blk (pre ev (s + cs.length)) H 0) ∧
      (∀ r < 2 ^ H, Holds m' (V + r) (if pre ev (s + cs.length) r then 1 else 0)) ∧
      Only (SrcWr38 L V C I cs.length) m m' ∧
      k ≤ 170 * cs.length + 90 * evAll.length + 40 * (H * evAll.length) +
        (1044 * L.b + 900) * (srcIds38 H ev s cs a0 st0).2.2 + 3 := by
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, cc1, cc2⟩ := lay
  obtain ⟨ie1, io1, ii1, ef, of, iF, ie, iio⟩ := io
  have hH : 0 < 2 ^ H := Nat.two_pow_pos H
  have nWr : ∀ x, (x < V ∨ L.inv + 2 * L.capI ≤ x) → ¬ (I ≤ x ∧ x < I + cs.length) →
      ¬ SrcWr38 L V C I cs.length x := fun x h1 h2 h ↦ by
    unfold SrcWr38 WrD38 at h; omega
  refine MemSpec.mono (MemSpec.whileCell (G := SrcG)
    (SrcInv L V C E O I H ev evAll s cs a0 st0 cC Q0 m) (fun g ↦ cs.length - g.k)
    (fun g ↦ 170 * (cs.length - g.k) + 90 * (evAll.length - g.j) +
      40 * (H * (evAll.length - g.j)) +
      (1044 * L.b + 900) * (srcIds38 H ev (s + g.k) (cs.drop g.k) g.a g.st).2.2)
    (by omega) ?_ ?_ (g := ⟨0, 0, a0, st0, [], 0, cD⟩) ?_) ?_
  · rintro g m' inv
    exact ⟨_, inv.rem⟩
  · rintro g m1 v inv hv hz
    have hkN : g.k < cs.length := by
      by_contra hc
      have h0 : cs.length - g.k = 0 := by omega
      have := inv.rem
      rw [h0] at this
      unfold Holds at this
      rw [hv] at this
      exact hz (Value.word.inj (Option.some.inj this))
    have hk1 := inv.hk
    have hj1 := inv.hj
    obtain ⟨c, hc⟩ : ∃ c, c = cs.getD g.k 0 := ⟨_, rfl⟩
    have hcget : cs[g.k] = c := by
      rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkN]; rfl
    have hcs' : cs.drop g.k = c :: cs.drop (g.k + 1) := by
      rw [List.drop_eq_getElem_cons hkN, hcget]
    have hcm : c ∈ cs := hcget ▸ List.getElem_mem hkN
    have hcN : c < cs.length := hcs c hcm
    have hcnot : c ∉ cs.take g.k := by
      have h2 := nd
      rw [← List.take_append_drop g.k cs, hcs'] at h2
      intro hm
      exact (List.nodup_append.1 h2).2.2 c hm c List.mem_cons_self rfl
    obtain ⟨R, hRdef⟩ : ∃ R, R = internD (pre ev (s + g.k + 1)) (evRows ev (s + g.k)) H 0 g.a g.st :=
      ⟨_, rfl⟩
    obtain ⟨b, hbdef⟩ : ∃ b, b = bLen (s + g.k) (evAll.drop g.j) := ⟨_, rfl⟩
    have hbl : b ≤ evAll.length - g.j := by
      rw [hbdef, ← List.length_drop]; exact bLen_le _ _
    have hdec := inv.dec
    rw [hcs', srcIds38_cons, ← hRdef] at hdec
    have hQ1 := hQ
    rw [hdec] at hQ1
    simp only at hQ1
    have arr1 : EvArr m1 E evAll := fun t ht ↦
      ⟨(inv.fr _ (by omega) (nWr _ (by omega) (by omega))).trans (arr t ht).1,
        (inv.fr _ (by omega) (nWr _ (by omega) (by omega))).trans (arr t ht).2⟩
    have oc1 : Holds m1 (O + g.k) c := by
      have := (inv.fr _ (by omega) (nWr _ (by omega) (by omega))).trans (ord g.k hkN)
      rw [← hc] at this; exact this
    have hchg : ∀ i < 2 ^ H, pre ev (s + g.k + 1) (0 * 2 ^ H + i) ≠ pre ev (s + g.k) (0 * 2 ^ H + i) →
        0 * 2 ^ H + i ∈ evRows ev (s + g.k) := fun i _ h ↦ pre_succ_chg ev _ _ h
    obtain ⟨w1, x1, ca1, ra1, -, -⟩ := internD_spec (pre ev (s + g.k + 1)) (pre ev (s + g.k))
      (evRows ev (s + g.k)) H 0 g.a g.st inv.wf inv.ra hchg
    rw [← hRdef] at w1 x1 ca1 ra1
    obtain ⟨-, bx2, bx3⟩ := block_exit (hs.sublist (List.drop_sublist g.j evAll)) inv.ge
    rw [← hbdef, List.drop_drop] at bx2 bx3
    refine MemSpec.mono (posS_spec (W := W) (S := S) lay' ie1 ef (p := s + g.k) (j := g.j)
      (a := g.a) (k := g.k) (c := c) (rem := cs.length - g.k) (O := O) (st := g.st) (cD := g.cD)
      (Q := Q0 + 3 * g.cnt) capOK (hs.sublist (List.drop_sublist _ _)) inv.ge
      (inv.evr _ le_rfl) hrow hpos (by omega) hj1 (by omega) (by omega) (by omega) (by omega)
      (by omega) arr1 inv.rem inv.pos inv.ptr inv.pend inv.root inv.optr oc1 inv.rep inv.wf inv.ra
      inv.bud (by rw [← hRdef]; omega) inv.col) ?_
    rintro k1 m2 ⟨cD', r0, r1, r2, r3, r4, r6, rI, rep2, bud2, col2, fr2, hk1'⟩
    rw [← hRdef] at r4 rI rep2 bud2 hk1'
    rw [← hbdef] at r2 hk1'
    refine ⟨⟨g.k + 1, g.j + b, R.out, R.st, g.ids ++ [(c, R.out)], g.cnt + R.cnt, cD'⟩,
      { hk := by show g.k + 1 ≤ cs.length; omega
        hj := by show g.j + b ≤ evAll.length; omega
        rem := by
          show Holds m2 C (cs.length - (g.k + 1))
          rw [show cs.length - (g.k + 1) = cs.length - g.k - 1 by omega]; exact r0
        pos := r1
        ptr := r2
        pend := r3
        root := r4
        optr := r6
        rep := rep2
        wf := w1
        ra := ra1
        ext := inv.ext.trans x1
        cache := ca1.trans inv.cache
        bud := by
          show NsBudget38 L.b (Q0 + 3 * (g.cnt + R.cnt)) cD' cC R.st
          rw [Nat.mul_add, ← Nat.add_assoc]; exact bud2
        col := col2
        ge := bx2
        evr := fun q hq ↦ by
          have hq' : s + g.k + 1 ≤ q := hq
          exact (inv.evr q (by omega)).trans (bx3 q hq')
        dec := by
          show srcIds38 H ev s cs a0 st0 =
            ((g.ids ++ [(c, R.out)]) ++
              (srcIds38 H ev (s + g.k + 1) (cs.drop (g.k + 1)) R.out R.st).1,
              (srcIds38 H ev (s + g.k + 1) (cs.drop (g.k + 1)) R.out R.st).2.1,
              (g.cnt + R.cnt) + (srcIds38 H ev (s + g.k + 1) (cs.drop (g.k + 1)) R.out R.st).2.2)
          rw [hdec]
          simp [List.append_assoc, Nat.add_assoc]
        keys := by
          show (g.ids ++ [(c, R.out)]).map Prod.fst = cs.take (g.k + 1)
          rw [List.map_append, inv.keys, List.take_add_one, List.getElem?_eq_getElem hkN, hcget]
          rfl
        out := by
          intro c' hc'
          show Holds m2 (I + c') (look38 (g.ids ++ [(c, R.out)]) c')
          rw [List.take_add_one, List.getElem?_eq_getElem hkN, hcget] at hc'
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hc' | rfl
          · have hc'k : c' ∈ g.ids.map Prod.fst := by rw [inv.keys]; exact hc'
            rw [look38_append_left _ hc'k]
            have hne : c' ≠ c := fun h ↦ hcnot (h ▸ hc')
            have hc'N : c' < cs.length := hcs c' (List.mem_of_mem_take hc')
            refine (fr2 _ (by omega) fun h ↦ ?_).trans (inv.out c' hc')
            unfold WrD38 at h; omega
          · have hck : c' ∉ g.ids.map Prod.fst := by rw [inv.keys]; exact hcnot
            rw [look38_snoc hck]; exact rI
        fr := inv.fr.trans (fr2.mono fun x h ↦ by unfold SrcWr38; unfold WrD38 at h ⊢; omega) },
      by show cs.length - (g.k + 1) < cs.length - g.k; omega, ?_⟩
    show k1 + 4 + (170 * (cs.length - (g.k + 1)) + 90 * (evAll.length - (g.j + b)) +
        40 * (H * (evAll.length - (g.j + b))) +
        (1044 * L.b + 900) * (srcIds38 H ev (s + g.k + 1) (cs.drop (g.k + 1)) R.out R.st).2.2) ≤
      170 * (cs.length - g.k) + 90 * (evAll.length - g.j) + 40 * (H * (evAll.length - g.j)) +
        (1044 * L.b + 900) * (srcIds38 H ev (s + g.k) (cs.drop g.k) g.a g.st).2.2
    rw [hcs', srcIds38_cons, ← hRdef]
    simp only
    have e1 : H * (evAll.length - g.j) = H * (evAll.length - (g.j + b)) + H * b := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [e1, Nat.mul_add (1044 * L.b + 900)]
    omega
  · exact
      { hk := Nat.zero_le _
        hj := Nat.zero_le _
        rem := c0
        pos := c1
        ptr := by show Holds m (C + 2) (E + 2 * 0); simpa using c2
        pend := c3
        root := c4
        optr := c6
        rep := rep
        wf := wf
        ra := ha
        ext := Ext.refl _
        cache := rfl
        bud := bud
        col := vC
        ge := hge
        evr := hev
        dec := by simp
        keys := rfl
        out := fun c hc ↦ by simp at hc
        fr := Only.refl _ _ }
  · rintro k m' ⟨g, inv, hz, hk⟩
    have h0 := holds_zero inv.rem hz (by omega)
    have hk1 := inv.hk
    have hkN : g.k = cs.length := by omega
    have hdec := inv.dec
    rw [hkN, List.drop_length, srcIds38_nil] at hdec
    simp only [List.append_nil, Nat.add_zero] at hdec
    simp only [Nat.sub_zero, Nat.add_zero, List.drop_zero] at hk
    have hout := inv.out
    have hroot := inv.root
    have hra := inv.ra
    have hcol := inv.col
    rw [hkN] at hra hcol
    rw [hkN, List.take_length] at hout
    rw [hdec]
    refine ⟨g.cD, g.a, fun c hc ↦ hout c hc, inv.rep, inv.bud, inv.wf, inv.ext, inv.cache, hroot,
      hra, hcol, inv.fr, ?_⟩
    rw [hdec] at hk
    simp only at hk ⊢
    omega

end Loop

public theorem srcIds38_cnt_le (H : ℕ) (ev : List (ℕ × ℕ)) {cs : List ℕ} (nd : cs.Nodup)
    (s a : ℕ) (st : PState) (wf : WF st.dict st.fresh)
    (ha : Rep st.dict H 0 a (blk (pre ev s) H 0)) :
    (srcIds38 H ev s cs a st).2.2 ≤
      cs.length + 2 * H * ev.countP (fun e ↦ decide (s ≤ e.1 ∧ e.1 < s + cs.length)) :=
  (srcIds38_spec H ev (fun c i ↦ pre ev (s + cs.idxOf c + 1) i) cs s a st wf ha
    (fun j hj i _ ↦ by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        nd.idxOf_getElem j hj])).2.2.2.2.2

public theorem srcIds38M_safe {w : ℕ} (U : Catalogue w) {L : DictLayout38} {V G W S H C E O I : ℕ}
    (lay : SrcLay38 w L V G W S H C) {ev evAll : List (ℕ × ℕ)} {s : ℕ} {cs : List ℕ}
    (io : SrcIO38 w L V E O I cs.length evAll.length)
    (hs : evAll.Pairwise EvLt) (hge : ∀ e ∈ evAll, s ≤ e.1)
    (hev : ∀ q, s ≤ q → evRows ev q = evRows evAll q)
    (hrow : ∀ e ∈ evAll, e.2 < 2 ^ H) (hpos : ∀ e ∈ evAll, e.1 < 2 ^ w)
    (hsN : s + cs.length < 2 ^ w) (nd : cs.Nodup) (hcs : ∀ c ∈ cs, c < cs.length)
    {a0 : ℕ} {st0 : PState} {cD cC Q0 Qmax : ℕ}
    (capOK : ∀ (Q' n cD' : ℕ) (st' : PState), NsBudget38 L.b Q' cD' cC st' → Q' + 3 * n ≤ Qmax →
      cD' + 12 * L.b * n ≤ L.capD ∧ st'.fresh + 3 * n < L.capI)
    {m : Mem w} (arr : EvArr m E evAll) (ord : OrdArr m O cs)
    (c0 : Holds m C cs.length) (c1 : Holds m (C + 1) s) (c2 : Holds m (C + 2) E)
    (c3 : Holds m (C + 3) (E + 2 * evAll.length)) (c4 : Holds m (C + 4) a0)
    (c6 : Holds m (C + 6) O)
    (rep : DictRep38 L m st0 cD cC) (wf : WF st0.dict st0.fresh)
    (ha : Rep st0.dict H 0 a0 (blk (pre ev s) H 0)) (bud : NsBudget38 L.b Q0 cD cC st0)
    (hQ : Q0 + 3 * (srcIds38 H ev s cs a0 st0).2.2 ≤ Qmax)
    (vC : ∀ r < 2 ^ H, Holds m (V + r) (if pre ev s r then 1 else 0)) :
    SafeAtG U (srcIds38M L W S V G H C I) m :=
  SafeAtG.of_realFree_memSpec (srcIds38M_realFree L W S V G H C I)
    (srcIds38M_spec lay io hs hge hev hrow hpos hsN nd hcs capOK arr ord c0 c1 c2 c3 c4 c6 rep wf
      ha bud hQ vC)

@[expose] public def NsOut38 (n t g X len : ℕ) : Prop :=
  X + len ≤ nsBase38 n t g ∨ nsBase38 n t g + stride38 n ≤ X

section Ns
variable {n t g b : ℕ}

public theorem nsSrcLay38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    SrcLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsV38 n t g) (nsG38 n t g) (nsW38 n t g)
      (nsS38 n t g) H (nsR38 n t g b) := by
  have lay := nsStepLay38 hn ht hg hb hH
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨h3, -⟩ := nsPow38 z
  have hb2 := hb.2
  refine ⟨lay.ok, lay.vg, lay.gw, lay.ws, lay.sk, lay.hb, lay.r1, ?_⟩
  simp only [nsR38, nsDictS38]
  omega

theorem nsInvEnd38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : b < wordWidth 96 n) :
    (nsDictS38 n t g b).inv + 2 * (nsDictS38 n t g b).capI ≤ nsBase38 n t g + stride38 n := by
  obtain ⟨-, -, h67, h712, h16, -, e2, -, es, -⟩ := nsNum38 hn ht hg hb
  simp only [nsDictS38, e2, es]
  omega

public theorem nsSrcIO38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : b < wordWidth 96 n)
    {E O I N nE : ℕ} (hE : NsOut38 n t g E (2 * nE)) (hO : NsOut38 n t g O N)
    (hI : NsOut38 n t g I N) (ef : E + 2 * nE < 2 ^ wordWidth 96 n)
    (of : O + N < 2 ^ wordWidth 96 n) (iF : I + N < 2 ^ wordWidth 96 n)
    (ie : I + N ≤ E ∨ E + 2 * nE ≤ I) (io : I + N ≤ O ∨ O + N ≤ I) :
    SrcIO38 (wordWidth 96 n) (nsDictS38 n t g b) (nsV38 n t g) E O I N nE := by
  have h := nsInvEnd38 hn ht hg hb
  unfold NsOut38 at hE hO hI
  refine ⟨?_, ?_, ?_, ef, of, iF, ie, io⟩ <;> simp only [nsV38] <;> omega

public theorem nsSrcWr38_in (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {I N a : ℕ}
    (h : SrcWr38 (nsDictS38 n t g b) (nsV38 n t g) (nsR38 n t g b) I N a) :
    InNs38 n t g a ∨ (I ≤ a ∧ a < I + N) := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, -⟩ := nsNum38 hn ht hg hb
  have h0 := nsSHead38 hn hb
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨h3, -⟩ := nsPow38 z
  simp only [SrcWr38, WrD38, nsDictS38, nsV38, nsR38, e1, e2, e3] at h
  unfold InNs38
  rw [es]
  omega

set_option maxHeartbeats 4000000 in

public theorem nsSrcIds38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {E O I : ℕ} {ev evAll : List (ℕ × ℕ)} {s : ℕ}
    {cs : List ℕ} (hE : NsOut38 n t g E (2 * evAll.length)) (hO : NsOut38 n t g O cs.length)
    (hI : NsOut38 n t g I cs.length) (ef : E + 2 * evAll.length < 2 ^ wordWidth 96 n)
    (of : O + cs.length < 2 ^ wordWidth 96 n) (iF : I + cs.length < 2 ^ wordWidth 96 n)
    (ie : I + cs.length ≤ E ∨ E + 2 * evAll.length ≤ I)
    (io : I + cs.length ≤ O ∨ O + cs.length ≤ I)
    (hs : evAll.Pairwise EvLt) (hge : ∀ e ∈ evAll, s ≤ e.1)
    (hev : ∀ q, s ≤ q → evRows ev q = evRows evAll q)
    (hrow : ∀ e ∈ evAll, e.2 < 2 ^ H) (hpos : ∀ e ∈ evAll, e.1 < 2 ^ wordWidth 96 n)
    (hsN : s + cs.length < 2 ^ wordWidth 96 n) (nd : cs.Nodup) (hcs : ∀ c ∈ cs, c < cs.length)
    {a0 : ℕ} {st0 : PState} {cD cC Q0 : ℕ} {m : Mem (wordWidth 96 n)}
    (arr : EvArr m E evAll) (ord : OrdArr m O cs)
    (c0 : Holds m (nsR38 n t g b) cs.length) (c1 : Holds m (nsR38 n t g b + 1) s)
    (c2 : Holds m (nsR38 n t g b + 2) E)
    (c3 : Holds m (nsR38 n t g b + 3) (E + 2 * evAll.length))
    (c4 : Holds m (nsR38 n t g b + 4) a0) (c6 : Holds m (nsR38 n t g b + 6) O)
    (rep : DictRep38 (nsDictS38 n t g b) m st0 cD cC) (wf : WF st0.dict st0.fresh)
    (ha : Rep st0.dict H 0 a0 (blk (pre ev s) H 0)) (bud : NsBudget38 b Q0 cD cC st0)
    (hQ : Q0 + 3 * (srcIds38 H ev s cs a0 st0).2.2 ≤ 3 * zz38 n ^ 6)
    (vC : ∀ r < 2 ^ H, Holds m (nsV38 n t g + r) (if pre ev s r then 1 else 0)) :
    MemSpec (srcIds38M (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (nsV38 n t g)
        (nsG38 n t g) H (nsR38 n t g b) I) m fun k m' ↦ ∃ cD' a',
      (∀ c ∈ cs, Holds m' (I + c) (look38 (srcIds38 H ev s cs a0 st0).1 c)) ∧
      DictRep38 (nsDictS38 n t g b) m' (srcIds38 H ev s cs a0 st0).2.1 cD' cC ∧
      NsBudget38 b (Q0 + 3 * (srcIds38 H ev s cs a0 st0).2.2) cD' cC
        (srcIds38 H ev s cs a0 st0).2.1 ∧
      WF (srcIds38 H ev s cs a0 st0).2.1.dict (srcIds38 H ev s cs a0 st0).2.1.fresh ∧
      Ext st0 (srcIds38 H ev s cs a0 st0).2.1 ∧
      (srcIds38 H ev s cs a0 st0).2.1.cache = st0.cache ∧
      Holds m' (nsR38 n t g b + 4) a' ∧
      Rep (srcIds38 H ev s cs a0 st0).2.1.dict H 0 a' (blk (pre ev (s + cs.length)) H 0) ∧
      (∀ r < 2 ^ H, Holds m' (nsV38 n t g + r) (if pre ev (s + cs.length) r then 1 else 0)) ∧
      Only (fun x ↦ InNs38 n t g x ∨ (I ≤ x ∧ x < I + cs.length)) m m' ∧
      k ≤ 170 * cs.length + 90 * evAll.length + 40 * (H * evAll.length) +
        (1044 * b + 900) * (srcIds38 H ev s cs a0 st0).2.2 + 3 ∧
      k ≤ 170 * cs.length + 90 * evAll.length + 40 * (H * evAll.length) +
        (1044 * b + 900) * (cs.length +
          2 * H * ev.countP (fun e ↦ decide (s ≤ e.1 ∧ e.1 < s + cs.length))) + 3 := by
  have capOK : ∀ (Q' k cD' : ℕ) (st' : PState), NsBudget38 (nsDictS38 n t g b).b Q' cD' cC st' →
      Q' + 3 * k ≤ 3 * zz38 n ^ 6 →
      cD' + 12 * (nsDictS38 n t g b).b * k ≤ (nsDictS38 n t g b).capD ∧
        st'.fresh + 3 * k < (nsDictS38 n t g b).capI := fun Q' k cD' st' hb' hq ↦ by
    obtain ⟨x1, -, x3⟩ := nsCap38 (t := t) (g := g) hn hb.2 hb' hq
    exact ⟨x1, x3⟩
  have hcnt := srcIds38_cnt_le H ev nd s a0 st0 wf ha
  refine MemSpec.mono (srcIds38M_spec (nsSrcLay38 hn ht hg hb hH)
    (nsSrcIO38 hn ht hg hb.2 hE hO hI ef of iF ie io) hs hge hev hrow hpos hsN nd hcs capOK arr
    ord c0 c1 c2 c3 c4 c6 rep wf ha bud hQ vC) ?_
  rintro k m' ⟨cD', a', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨cD', a', h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10.mono fun x h ↦ nsSrcWr38_in hn ht hg hb.2 h, h11, ?_⟩
  have := Nat.mul_le_mul_left (1044 * b + 900) hcnt
  have eb : (nsDictS38 n t g b).b = b := rfl
  rw [eb] at h11
  omega

end Ns

@[expose] public def storeBlk38 (base v : ℕ) : List ℕ → Stmt
  | [] => storeConstCell v base
  | u :: us => .seq (storeConstCell v base) (storeBlk38 (base + 1) u us)

public theorem storeBlk38_realFree (base v : ℕ) (vs : List ℕ) :
    (storeBlk38 base v vs).RealFree = true := by
  induction vs generalizing base v with
  | nil => rfl
  | cons u us ih => exact ih (base + 1) u

theorem storeBlk38_spec {w : ℕ} (vs : List ℕ) : ∀ (base v : ℕ) (m : Mem w),
    base + vs.length < 2 ^ w → v < 2 ^ w → (∀ u ∈ vs, u < 2 ^ w) →
    MemSpec (storeBlk38 base v vs) m fun k m' ↦
      (∀ i < vs.length + 1, Holds m' (base + i) ((v :: vs).getD i 0)) ∧
      Only (fun x ↦ base ≤ x ∧ x < base + vs.length + 1) m m' ∧ k ≤ 3 * (vs.length + 1) := by
  induction vs with
  | nil =>
    intro base v m hb hv _
    unfold storeBlk38
    mlast storeConstCell_spec
    refine ⟨fun i hi ↦ ?_, Only.upd (Only.refl _ _) (by simp only [List.length_nil]; omega)
      (by simpa using hb), by simp⟩
    obtain rfl : i = 0 := by simpa using hi
    show Holds _ (base + 0) v
    hread
  | cons u us ih =>
    intro base v m hb hv hu
    simp only [List.length_cons] at hb
    unfold storeBlk38
    refine MemSpec.bind (storeConstCell_spec hv (by omega)) ?_
    rintro k1 m1 ⟨rfl, rfl⟩
    refine MemSpec.mono (ih (base + 1) u _ (by omega) (hu u (by simp))
      (fun x hx ↦ hu x (by simp [hx]))) ?_
    rintro k m' ⟨h1, h2, h3⟩
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rcases i with _ | i
      · refine (h2 base (by omega) (by omega)).trans ?_
        show Holds (cellUpdate m base _) (base + 0) v
        hread
      · have := h1 i (by simpa using hi)
        rw [show base + 1 + i = base + (i + 1) by omega] at this
        simpa using this
    · refine (Only.upd (Only.refl _ _) (P := fun x ↦ base ≤ x ∧ x < base + (us.length + 1) + 1)
        (by omega) (by omega)).trans (h2.mono fun x hx ↦ by omega)
    · simp only [List.length_cons]; omega

@[expose] public def evDemo38 : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 1), (3, 0), (3, 1)]

public theorem demo_src38 :
    srcIds38 2 evDemo38 0 [0, 2, 1, 3] 0 PState.empty =
      srcIds38 req1.H req1.evA 0 req1.ordA 0 PState.empty ∧
    (srcIds38 2 evDemo38 0 [0, 2, 1, 3] 0 PState.empty).1 = r1.idsA ∧
    r1.idsA = [(0, 2), (2, 0), (1, 4), (3, 2)] ∧
    (srcIds38 2 evDemo38 0 [0, 2, 1, 3] 0 PState.empty).2.2 ≤ 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · decide

@[expose] public def srcDemo38 (n t g : ℕ) : Stmt :=
  .seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeBlk38 (nsV38 n t g) 0 [0, 0, 0])
  (.seq (storeBlk38 (wsBase38 n) 0 [0, 1, 0, 2, 1, 3, 0, 3, 1, 0, 2, 1, 3])
  (.seq (storeBlk38 (nsR38 n t g (keyBits38 n)) 4
      [0, wsBase38 n, wsBase38 n + 10, 0, 0, wsBase38 n + 10])
    (srcIds38M (nsDictS38 n t g (keyBits38 n)) (nsW38 n t g) (nsS38 n t g) (nsV38 n t g)
      (nsG38 n t g) 2 (nsR38 n t g (keyBits38 n)) (wsBase38 n + 14)))))

public theorem srcDemo38_realFree (n t g : ℕ) : (srcDemo38 n t g).RealFree = true := by
  simp only [srcDemo38, Stmt.RealFree, storeBlk38_realFree, srcIds38M_realFree, Bool.and_true]
  rfl

set_option maxHeartbeats 8000000 in

public theorem srcDemo38_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (srcDemo38 n t g) m fun k m' ↦
      Holds m' (wsBase38 n + 14) 2 ∧ Holds m' (wsBase38 n + 15) 4 ∧
      Holds m' (wsBase38 n + 16) 0 ∧ Holds m' (wsBase38 n + 17) 2 ∧
      (∀ c ∈ req1.ordA, Holds m' (wsBase38 n + 14 + c) (look38 r1.idsA c)) ∧
      (∃ cD, DictRep38 (nsDictS38 n t g (keyBits38 n)) m'
        (srcIds38 req1.H req1.evA 0 req1.ordA 0 PState.empty).2.1 cD 1 ∧
        NsBudget38 (keyBits38 n) (3 * (srcIds38 req1.H req1.evA 0 req1.ordA 0 PState.empty).2.2)
          cD 1 (srcIds38 req1.H req1.evA 0 req1.ordA 0 PState.empty).2.1) ∧
      k ≤ 1641 + 20 * (1044 * keyBits38 n + 900) := by
  have hb := (nsHyp38_sat hn).1
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨-, -, -, -, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, p11, p7, -, p6⟩ := nsPow38 z
  have hinv := nsInvEnd38 hn ht hg hb.2
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨s37, s38, s39, sw, s256⟩ := seg38_facts n
  have l6 := ell38 hn
  obtain ⟨d1, d2, d4, d4'⟩ := demo_src38
  have hb2 := hb.2
  have hz6 : 64 ≤ zz38 n ^ 6 := le_trans z (Nat.le_self_pow (by norm_num) _)

  have eE : wsBase38 n = 38 * seg n := s38
  have hV : nsV38 n t g = nsBase38 n t g := rfl
  unfold srcDemo38
  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro c0 m0 ⟨R0, -, -, rfl⟩
  have fV : nsV38 n t g + 3 < 2 ^ wordWidth 96 n := by simp only [nsV38]; omega
  refine MemSpec.bind (storeBlk38_spec [0, 0, 0] _ _ m0 fV (by omega) (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)) ?_
  rintro k1 m1 ⟨H1, O1, K1⟩
  refine MemSpec.bind (storeBlk38_spec [0, 1, 0, 2, 1, 3, 0, 3, 1, 0, 2, 1, 3] _ _ m1
    (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)) ?_
  rintro k2 m2 ⟨H2, O2, K2⟩
  refine MemSpec.bind (storeBlk38_spec [0, wsBase38 n, wsBase38 n + 10, 0, 0, wsBase38 n + 10]
    _ _ m2 (by simp only [List.length_cons, List.length_nil, nsR38]; omega) (by omega)
    (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)) ?_
  rintro k3 m3 ⟨H3, O3, K3⟩
  simp only [List.length_cons, List.length_nil] at H1 O1 K1 H2 O2 K2 H3 O3 K3

  have rep3 : DictRep38 (nsDictS38 n t g (keyBits38 n)) m3 PState.empty 1 1 :=
    dictRep38_congrNs ok R0 fun a fa ho ↦ by
      have hi := hinv
      simp only [OwnedNs38, nsDictS38] at ho hi
      refine (O3 a fa ?_).trans ((O2 a fa ?_).trans (O1 a fa ?_)) <;>
        simp only [nsR38, nsV38] <;> omega
  have g2 : ∀ i < 14, Holds m3 (wsBase38 n + i)
      ([0, 0, 1, 0, 2, 1, 3, 0, 3, 1, 0, 2, 1, 3].getD i 0) := fun i hi ↦
    (O3 _ (by omega) (by simp only [nsR38]; omega)).trans (H2 i (by omega))
  have g1 : ∀ i < 4, Holds m3 (nsV38 n t g + i) 0 := fun i hi ↦ by
    have := (O3 _ (by simp only [nsV38]; omega) (by simp only [nsR38, nsV38]; omega)).trans
      ((O2 _ (by simp only [nsV38]; omega) (by simp only [nsV38]; omega)).trans (H1 i (by omega)))
    interval_cases i <;> exact this
  have arr : EvArr m3 (wsBase38 n) evDemo38 := by
    intro t' ht'
    have : t' < 5 := ht'
    refine ⟨?_, ?_⟩
    · have := g2 (2 * t') (by omega)
      interval_cases t' <;> exact this
    · have := g2 (2 * t' + 1) (by omega)
      rw [← Nat.add_assoc] at this
      interval_cases t' <;> exact this
  have ord : OrdArr m3 (wsBase38 n + 10) [0, 2, 1, 3] := by
    intro k hk
    have : k < 4 := hk
    have e : wsBase38 n + 10 + k = wsBase38 n + (10 + k) := by omega
    rw [e]
    interval_cases k <;> exact g2 _ (by omega)
  have p0 : pre evDemo38 0 = fun _ ↦ false := funext fun i ↦ by simp [pre]
  have vC : ∀ r < 2 ^ 2, Holds m3 (nsV38 n t g + r) (if pre evDemo38 0 r then 1 else 0) := by
    intro r hr
    rw [p0]
    exact g1 r (by simpa using hr)
  have ha : Rep PState.empty.dict 2 0 0 (blk (pre evDemo38 0) 2 0) := by
    rw [p0, blk_false]; exact rep_zero _ _ _
  have hQ : 0 + 3 * (srcIds38 2 evDemo38 0 [0, 2, 1, 3] 0 PState.empty).2.2 ≤ 3 * zz38 n ^ 6 := by
    omega
  have hE1 : ∀ e ∈ evDemo38, e.1 ≤ 3 ∧ e.2 < 4 := by decide
  have hsrt : evDemo38.Pairwise EvLt := by
    unfold evDemo38 EvLt
    decide
  have hlen : evDemo38.length = 5 := rfl
  have hlen4 : [0, 2, 1, 3].length = 4 := rfl
  have g3 : ∀ i < 7, Holds m3 (nsR38 n t g (keyBits38 n) + i)
      ([4, 0, wsBase38 n, wsBase38 n + 10, 0, 0, wsBase38 n + 10].getD i 0) := H3
  refine MemSpec.mono (nsSrcIds38_spec (E := wsBase38 n) (O := wsBase38 n + 10)
    (I := wsBase38 n + 14) (ev := evDemo38) (evAll := evDemo38) (s := 0) (cs := [0, 2, 1, 3])
    (H := 2) (a0 := 0) (st0 := PState.empty) (cD := 1) (cC := 1) (Q0 := 0)
    hn ht hg hb (by omega) (by right; omega)
    (by right; omega) (by right; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hsrt (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ rfl) (fun e he ↦ (hE1 e he).2)
    (fun e he ↦ by have := (hE1 e he).1; omega) (by omega) (by decide) (by decide)
    arr ord (g3 0 (by omega)) (g3 1 (by omega)) (g3 2 (by omega)) (g3 3 (by omega))
    (g3 4 (by omega)) (g3 6 (by omega)) rep3 (PState.empty_good []).wf ha (nsBudget38_init _)
    hQ vC) ?_
  rintro k m' ⟨cD', a', h1, h2, h3, -, -, -, -, -, -, -, h11, -⟩
  have h1' : ∀ c ∈ req1.ordA, Holds m' (wsBase38 n + 14 + c) (look38 r1.idsA c) := by
    intro c hc
    have := h1 c hc
    rwa [d2] at this
  rw [d4] at h1'
  have hcnt := Nat.mul_le_mul_left (1044 * keyBits38 n + 900) d4'
  rw [d1] at h2 h3 hcnt h11
  refine ⟨h1' 0 (by decide), h1' 1 (by decide), h1' 2 (by decide), h1' 3 (by decide), ?_,
    ⟨cD', h2, by simpa using h3⟩, ?_⟩
  · rw [d4]; exact h1'
  · omega

public theorem srcDemo38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (srcDemo38 n t g) m :=
  SafeAtG.of_realFree_memSpec (srcDemo38_realFree n t g) (srcDemo38_spec hn ht hg m)

end BeyondImp038SrcMachine

#print axioms BeyondImp038SrcMachine.pre_succ_togL
#print axioms BeyondImp038SrcMachine.pre_succ_chg
#print axioms BeyondImp038SrcMachine.srcIds38M_realFree
#print axioms BeyondImp038SrcMachine.flagS_spec
#print axioms BeyondImp038SrcMachine.evLoop_spec
#print axioms BeyondImp038SrcMachine.SrcLay38.dLay
#print axioms BeyondImp038SrcMachine.posS_spec
#print axioms BeyondImp038SrcMachine.srcIds38M_spec
#print axioms BeyondImp038SrcMachine.srcIds38_cnt_le
#print axioms BeyondImp038SrcMachine.srcIds38M_safe
#print axioms BeyondImp038SrcMachine.nsSrcLay38
#print axioms BeyondImp038SrcMachine.nsSrcIO38
#print axioms BeyondImp038SrcMachine.nsSrcWr38_in
#print axioms BeyondImp038SrcMachine.nsSrcIds38_spec
#print axioms BeyondImp038SrcMachine.storeBlk38_realFree
#print axioms BeyondImp038SrcMachine.demo_src38
#print axioms BeyondImp038SrcMachine.srcDemo38_realFree
#print axioms BeyondImp038SrcMachine.srcDemo38_spec
#print axioms BeyondImp038SrcMachine.srcDemo38_safe
