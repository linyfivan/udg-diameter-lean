module

public import BeyondImp038SrcMachineAudit
public import BeyondImp038DescMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038OpMachine
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
  BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038SrcMachine BeyondImp038DescMachine

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

public theorem outRows38_flat (d : List DEnt) (H : ℕ) : ∀ ids : List ℕ,
    (outRows38 d H ids).1.flatten = descRows d H ids ∧ (outRows38 d H ids).2 = descAll d H ids
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | a :: b :: rest => by
    obtain ⟨e1, e2⟩ := outRows38_flat d H (b :: rest)
    have r1 : outRows38 d H (a :: b :: rest) =
        ((desc d H 0 a b).1 :: (outRows38 d H (b :: rest)).1,
          (desc d H 0 a b).2 + (outRows38 d H (b :: rest)).2) := rfl
    have r2 : descRows d H (a :: b :: rest) = (desc d H 0 a b).1 ++ descRows d H (b :: rest) := rfl
    have r3 : descAll d H (a :: b :: rest) = (desc d H 0 a b).2 + descAll d H (b :: rest) := rfl
    rw [r1, r2, r3, List.flatten_cons, e1, e2]
    exact ⟨rfl, rfl⟩

public theorem adjChg38_len (H : ℕ) : ∀ cols : List (ℕ → Bool),
    (adjChg38 H cols).flatten.length ≤ (cols.length - 1) * 2 ^ H
  | [] => by simp [adjChg38]
  | [_] => by simp [adjChg38]
  | v :: w :: rest => by
    have ih := adjChg38_len H (w :: rest)
    have e : adjChg38 H (v :: w :: rest) = chgRows H v w :: adjChg38 H (w :: rest) := rfl
    have hc : (chgRows H v w).length ≤ 2 ^ H := by
      unfold chgRows
      exact (List.length_filter_le _ _).trans (by simp)
    rw [e, List.flatten_cons, List.length_append]
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [show (rest.length + 1) * 2 ^ H = rest.length * 2 ^ H + 2 ^ H by ring]
    omega

public theorem orRun38_append (H : ℕ) : ∀ (xs ys : List (ℕ × ℕ)) (st : PState),
    orRun38 H (xs ++ ys) st =
      ((orRun38 H xs st).1 ++ (orRun38 H ys (orRun38 H xs st).2.1).1,
        (orRun38 H ys (orRun38 H xs st).2.1).2.1,
        (orRun38 H xs st).2.2 + (orRun38 H ys (orRun38 H xs st).2.1).2.2)
  | [], ys, st => by simp [orRun38]
  | ab :: xs, ys, st => by
    have ih := orRun38_append H xs ys (orRec H 0 ab.1 ab.2 st).st
    have e1 : orRun38 H ((ab :: xs) ++ ys) st =
        ((orRec H 0 ab.1 ab.2 st).out :: (orRun38 H (xs ++ ys) (orRec H 0 ab.1 ab.2 st).st).1,
          (orRun38 H (xs ++ ys) (orRec H 0 ab.1 ab.2 st).st).2.1,
          (orRec H 0 ab.1 ab.2 st).cnt + (orRun38 H (xs ++ ys) (orRec H 0 ab.1 ab.2 st).st).2.2) :=
      rfl
    have e2 : orRun38 H (ab :: xs) st =
        ((orRec H 0 ab.1 ab.2 st).out :: (orRun38 H xs (orRec H 0 ab.1 ab.2 st).st).1,
          (orRun38 H xs (orRec H 0 ab.1 ab.2 st).st).2.1,
          (orRec H 0 ab.1 ab.2 st).cnt + (orRun38 H xs (orRec H 0 ab.1 ab.2 st).st).2.2) := rfl
    rw [e1, e2, ih]
    simp only [List.cons_append, Nat.add_assoc]

public theorem orRun38_length (H : ℕ) : ∀ (rs : List (ℕ × ℕ)) (st : PState),
    (orRun38 H rs st).1.length = rs.length
  | [], _ => rfl
  | ab :: rs, st => by
    have := orRun38_length H rs (orRec H 0 ab.1 ab.2 st).st
    show ((orRec H 0 ab.1 ab.2 st).out :: (orRun38 H rs (orRec H 0 ab.1 ab.2 st).st).1).length = _
    simp [this]

theorem look38_mem {ids : List (ℕ × ℕ)} {Pr : ℕ → ℕ → Prop} (h : ∀ x ∈ ids, Pr x.1 x.2)
    {c : ℕ} (hc : c ∈ ids.map Prod.fst) : Pr c (look38 ids c) := by
  induction ids with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : c = k
    · subst hk
      have : look38 ((c, v) :: xs) c = v := by simp [look38, List.lookup]
      rw [this]
      exact h _ List.mem_cons_self
    · have hk' : (c == k) = false := by simpa using hk
      have : look38 ((k, v) :: xs) c = look38 xs c := by simp only [look38, List.lookup, hk']
      rw [this]
      exact ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) (by simpa [hk] using hc)

theorem good_of_dict38 {P : List Call} {s t : PState} (g : Good P s) (wf : WF t.dict t.fresh)
    (hsub : s.dict ⊆ t.dict) (hc : t.cache = s.cache) : Good P t where
  wf := wf
  nd := hc ▸ g.nd
  disc := by
    rw [hc]
    intro c hcm
    obtain ⟨q, hq, h1, h2, h3⟩ := g.disc c hcm
    exact ⟨q, hq, rep_mono hsub h1, rep_mono hsub h2, rep_mono hsub h3⟩

theorem pre_zero38 (ev : List (ℕ × ℕ)) : pre ev 0 = fun _ ↦ false := by
  funext i; simp [pre]

theorem pre_mem38 {ev : List (ℕ × ℕ)} {s r : ℕ} (h : pre ev s r = true) : r ∈ ev.map Prod.snd := by
  by_contra hn
  have : ev.countP (fun e ↦ decide (e.1 < s ∧ e.2 = r)) = 0 := by
    rw [List.countP_eq_zero]
    intro e he hp
    simp only [decide_eq_true_eq] at hp
    exact hn (List.mem_map.2 ⟨e, he, hp.2⟩)
  unfold pre at h
  rw [this] at h
  simp at h

theorem getD_mem38 {xs : List (ℕ × ℕ)} {t : ℕ} (ht : t < xs.length) : xs.getD t (0, 0) ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

theorem take_succ_snd {xs : List (ℕ × ℕ)} {i : ℕ} (hi : i < xs.length) :
    (xs.take (i + 1)).map Prod.snd = (xs.take i).map Prod.snd ++ [(xs.getD i (0, 0)).2] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.map_singleton]
  congr 3
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem holds_zero38 {w : ℕ} {m : Mem w} {a x : ℕ} (h : Holds m a x)
    (hz : m (BitVec.ofNat w a) = some (.word 0)) (hx : x < 2 ^ w) : x = 0 := by
  unfold Holds at h
  rw [hz] at h
  have := congrArg BitVec.toNat (Value.word.inj (Option.some.inj h))
  simp [Nat.mod_eq_of_lt hx] at this
  omega

@[expose] public def clrBody38 (V C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 2) 1 (C + 8))
  (.seq (addConstCell (C + 9) (C + 8) V)
  (.seq (storeConstCell 0 (C + 10))
  (.seq (storeWordDeref (C + 10) (C + 9) 0)
  (.seq (addConstCell (C + 2) (C + 2) 2) (subConstCell C C 1)))))

@[expose] public def clr38 (V C : ℕ) : Stmt := whileCell C (clrBody38 V C)

public theorem clr38_realFree (V C : ℕ) : (clr38 V C).RealFree = true := rfl

@[expose] public def ClrWr38 (V H C a : ℕ) : Prop :=
  (V ≤ a ∧ a < V + 2 ^ H) ∨ a = C ∨ a = C + 2 ∨ (C + 8 ≤ a ∧ a < C + 11)

@[expose] public def clrV (v0 : ℕ → Bool) (rows : List ℕ) (r : ℕ) : ℕ :=
  if r ∈ rows then 0 else if v0 r then 1 else 0

set_option maxHeartbeats 4000000 in

public theorem clr38_spec {w V H C E : ℕ} {ev : List (ℕ × ℕ)} {v0 : ℕ → Bool}
    (vc : V + 2 ^ H ≤ C) (cf : C + 11 < 2 ^ w) (eo : E + 2 * ev.length ≤ V ∨ C + 11 ≤ E)
    (ef : E + 2 * ev.length < 2 ^ w) (hrow : ∀ e ∈ ev, e.2 < 2 ^ H)
    {m : Mem w} (arr : EvArr m E ev) (c0 : Holds m C ev.length) (c2 : Holds m (C + 2) E)
    (vC : ∀ r < 2 ^ H, Holds m (V + r) (if v0 r then 1 else 0)) :
    MemSpec (clr38 V C) m fun k m' ↦
      (∀ r < 2 ^ H, Holds m' (V + r) (clrV v0 (ev.map Prod.snd) r)) ∧
      Only (ClrWr38 V H C) m m' ∧ k ≤ 39 * ev.length + 3 := by
  have hH : 0 < 2 ^ H := Nat.two_pow_pos H
  have nW : ∀ t, t < 2 * ev.length → ¬ ClrWr38 V H C (E + t) := fun t ht h ↦ by
    unfold ClrWr38 at h; omega
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun i m' ↦ i ≤ ev.length ∧ Holds m' C (ev.length - i) ∧ Holds m' (C + 2) (E + 2 * i) ∧
      (∀ r < 2 ^ H, Holds m' (V + r) (clrV v0 ((ev.take i).map Prod.snd) r)) ∧
      Only (ClrWr38 V H C) m m')
    (fun i ↦ ev.length - i) (fun i ↦ 39 * (ev.length - i)) (by omega) ?_ ?_ (g := 0)
    ⟨by omega, by simpa using c0, by simpa using c2,
      fun r hr ↦ by simpa [clrV] using vC r hr, Only.refl _ _⟩) ?_
  · rintro i m' ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro i m1 v ⟨i1, i2, i3, i4, i5⟩ hv hz
    have hi : i < ev.length := by
      by_contra hc
      have h0 : ev.length - i = 0 := by omega
      rw [h0] at i2
      unfold Holds at i2
      rw [hv] at i2
      exact hz (Value.word.inj (Option.some.inj i2))
    set e := ev.getD i (0, 0) with he
    have hr : e.2 < 2 ^ H := hrow e (getD_mem38 hi)
    have eR : Holds m1 (E + 2 * i + 1) e.2 :=
      (i5 _ (by omega) (nW (2 * i + 1) (by omega))).trans (arr i hi).2
    unfold clrBody38
    mstep derefWordCell_spec (v := BitVec.ofNat w e.2) i3 (by hread)
    mstep addConstCell_spec (a := e.2) (by hread)
    mstep storeConstCell_spec
    mstep storeWordDeref_spec (p := e.2 + V) (by hread) (by hread)
    mstep addConstCell_spec (a := E + 2 * i) (by hread)
    mlast subConstCell_spec (a := ev.length - i) (by hread)
    refine ⟨i + 1, ⟨by omega, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
    · rw [show ev.length - (i + 1) = ev.length - i - 1 by omega]; hread
    · rw [show E + 2 * (i + 1) = E + 2 * i + 2 by ring]; hread
    · intro r hr'
      rw [take_succ_snd hi]
      by_cases hre : r = e.2
      · have : clrV v0 ((ev.take i).map Prod.snd ++ [e.2]) r = 0 := by simp [clrV, hre]
        rw [this, show V + r = e.2 + V + 0 by omega]
        hread
      · have : clrV v0 ((ev.take i).map Prod.snd ++ [e.2]) r =
            clrV v0 ((ev.take i).map Prod.snd) r := by simp [clrV, hre]
        rw [this]
        have := i4 r hr'
        hread
    · refine i5.trans ?_
      refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_)
        ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> first | omega | (unfold ClrWr38; omega)
  · rintro k m' ⟨i, ⟨i1, i2, -, i4, i5⟩, hz, hk⟩
    have : ev.length - i = 0 := holds_zero38 i2 hz (by omega)
    obtain rfl : i = ev.length := by omega
    rw [List.take_length] at i4
    exact ⟨i4, i5, by simp at hk; omega⟩

section Ns
variable {n t g b : ℕ}

public theorem opNum38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    segBase n arenaSeg38 + zz38 n ^ 16 ≤ nsBase38 n t g ∧
    nsBase38 n t g + zz38 n ^ 16 ≤ wsBase38 n ∧ wsBase38 n < segBase n (wsSeg38 + 1) ∧
    segBase n (wsSeg38 + 1) < 2 ^ wordWidth 96 n ∧ 2 ^ H ≤ zz38 n ∧ H ≤ b ∧
    2 * zz38 n + 9 * b + 100 ≤ zz38 n ^ 3 ∧
    zz38 n ^ 3 + 2 * zz38 n ^ 12 + 8 * zz38 n ^ 6 ≤ zz38 n ^ 16 ∧ zz38 n ^ 3 ≤ zz38 n ^ 12 ∧
    64 ≤ zz38 n ∧ stride38 n = zz38 n ^ 16 ∧
    invBase38 n t g = nsBase38 n t g + 2 * zz38 n ^ 12 ∧
    regBase38 n t g 1 = nsBase38 n t g + zz38 n ^ 12 := by
  obtain ⟨b1, b2, b3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨-, e38, e39, big, -⟩ := seg38_facts n
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨h3, -⟩ := nsPow38 z
  obtain ⟨-, a2, a3, a4, a5, e1, e2, -, es, -⟩ := nsNum38 hn ht hg hb.2
  obtain ⟨p2, hHb⟩ := nsH38 hb hH
  have hb2 := hb.2
  have m6 : zz38 n ^ 6 ≤ zz38 n ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have m3 : zz38 n ^ 3 ≤ zz38 n ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have m7 : zz38 n ^ 7 ≤ zz38 n ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have m11 : zz38 n ^ 11 ≤ zz38 n ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have ew : wsBase38 n = segBase n wsSeg38 := rfl
  refine ⟨by rw [es] at b1; exact b1, by omega, by omega, by omega, p2, hHb, by omega, by omega,
    by omega, z, es, e2, e1⟩

public theorem nsHead38_in (hn : 32 ≤ n) {x : ℕ} (h1 : nsBase38 n t g ≤ x)
    (h2 : x < nsBase38 n t g + zz38 n ^ 3) : InNs38 n t g x := by
  obtain ⟨z, -⟩ := zz38_facts hn
  have : zz38 n ^ 3 ≤ zz38 n ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold InNs38 stride38
  omega

public theorem nsWrW38_in (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : b < wordWidth 96 n)
    {a : ℕ} (h : Wr38 (nsDictS38 n t g b) (nsW38 n t g) a) : InNs38 n t g a :=
  nsStepWr38_inNs hn ht hg hb (Or.inl (by
    unfold Wr38 at h ⊢
    simp only [nsW38, nsV38] at h ⊢
    omega))

set_option maxHeartbeats 1000000 in

public theorem nsSOrRec38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {m : Mem (wordWidth 96 n)} {P : List Call}
    {st : PState} {cD cC Q : ℕ} (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (good : Good P st) (bud : NsBudget38 b Q cD cC st) {u v : ℕ} {x y : List Bool}
    (hu : Rep st.dict H 0 u x) (hv : Rep st.dict H 0 v y)
    (hQ : Q + 3 * (orRec H 0 u v st).cnt ≤ 3 * zz38 n ^ 6)
    (c4 : Holds m (nsW38 n t g + 4) H) (c5 : Holds m (nsW38 n t g + 5) 0)
    (c6 : Holds m (nsW38 n t g + 6) u) (c7 : Holds m (nsW38 n t g + 7) v) :
    MemSpec (orRec38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g)) m fun c m' ↦
      ∃ cD' cC', Holds m' (nsW38 n t g + 2) (orRec H 0 u v st).out ∧
        DictRep38 (nsDictS38 n t g b) m' (orRec H 0 u v st).st cD' cC' ∧
        NsBudget38 b (Q + 3 * (orRec H 0 u v st).cnt) cD' cC' (orRec H 0 u v st).st ∧
        Only (Wr38 (nsDictS38 n t g b) (nsW38 n t g)) m m' ∧
        c ≤ (2100 * b + 960) * (orRec H 0 u v st).cnt + 62 := by
  have lay := nsSOrLay38 hn ht hg hb hH
  obtain ⟨cap1, cap2, cap3⟩ := nsCap38 (t := t) (g := g) hn hb.2 bud hQ
  refine MemSpec.mono (orRec38_spec lay rep good ⟨le_rfl, by simp⟩ hu hv cap1 cap2 cap3 c4 c5 c6
    c7) ?_
  rintro c m' ⟨cD', cC', out, rep', -, hi1, -, hi2, only, cost⟩
  have eb : (nsDictS38 n t g b).b = b := rfl
  rw [eb] at hi1 hi2 cost
  have fr := orRec_fresh_le H 0 u v st
  obtain ⟨d1, d2, d3⟩ := bud
  have f1 : 4 * b * (Q + 3 * (orRec H 0 u v st).cnt) =
      4 * b * Q + 12 * b * (orRec H 0 u v st).cnt := by ring
  have f2 : 8 * b * (Q + 3 * (orRec H 0 u v st).cnt) =
      8 * b * Q + 24 * b * (orRec H 0 u v st).cnt := by ring
  exact ⟨cD', cC', out, rep', ⟨by omega, by omega, by omega⟩, only, cost⟩

end Ns

@[expose] public def orBody38 (L : DictLayout38) (W S H C IA IB : ℕ) : Stmt :=
  .seq (derefWordCell (C + 6) 0 (C + 8))
  (.seq (addConstCell (C + 9) (C + 8) IA)
  (.seq (derefWordCell (C + 9) 0 (W + 6))
  (.seq (addConstCell (C + 9) (C + 8) IB)
  (.seq (derefWordCell (C + 9) 0 (W + 7))
  (.seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5))
  (.seq (orRec38 L W S)
  (.seq (storeWordDeref (W + 2) (C + 2) 0)
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (addConstCell (C + 6) (C + 6) 1) (subConstCell C C 1)))))))))))

@[expose] public def orLoop38 (L : DictLayout38) (W S H C IA IB : ℕ) : Stmt :=
  whileCell C (orBody38 L W S H C IA IB)

public theorem orLoop38_realFree (L : DictLayout38) (W S H C IA IB : ℕ) :
    (orLoop38 L W S H C IA IB).RealFree = true := rfl

@[expose] public def OrWr38 (L : DictLayout38) (W C R0 N a : ℕ) : Prop :=
  Wr38 L W a ∨ (C ≤ a ∧ a < C + 12) ∨ (R0 + 1 ≤ a ∧ a < R0 + 1 + N)

theorem take_map_succ {ord : List ℕ} {f : ℕ → ℕ × ℕ} {j : ℕ} (hj : j < ord.length) :
    (ord.map f).take (j + 1) = (ord.map f).take j ++ [f (ord.getD j 0)] := by
  rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem drop_map_eq {ord : List ℕ} {f : ℕ → ℕ × ℕ} {j : ℕ} (hj : j < ord.length) :
    (ord.map f).drop j = f (ord.getD j 0) :: (ord.map f).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

section OrLoop
variable {n t g b : ℕ}

set_option maxHeartbeats 16000000 in

public theorem orLoop38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {N IA IB OU R0 : ℕ} {ord : List ℕ}
    (hl : ord.length = N)
    (lo : IA + N ≤ R0 + 1 ∧ IB + N ≤ R0 + 1 ∧ R0 + 1 + N ≤ nsBase38 n t g)
    (ou : nsBase38 n t g + stride38 n ≤ OU ∧ OU + N < 2 ^ wordWidth 96 n)
    {ia ib : ℕ → ℕ} {A B : ℕ → ℕ → Bool} {P : List Call} {st : PState} {cD cC Q : ℕ}
    (hreq : ∀ c ∈ ord, c < N ∧ (⟨A c, B c⟩ : Call) ∈ P ∧
      Rep st.dict H 0 (ia c) (blk (A c) H 0) ∧ Rep st.dict H 0 (ib c) (blk (B c) H 0))
    (good : Good P st) {m : Mem (wordWidth 96 n)}
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * (orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).2.2 ≤ 3 * zz38 n ^ 6)
    (aI : ∀ c ∈ ord, Holds m (IA + c) (ia c)) (bI : ∀ c ∈ ord, Holds m (IB + c) (ib c))
    (oU : OrdArr m OU ord) (c0 : Holds m (nsR38 n t g b) N)
    (c2 : Holds m (nsR38 n t g b + 2) (R0 + 1)) (c6 : Holds m (nsR38 n t g b + 6) OU) :
    MemSpec (orLoop38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) H (nsR38 n t g b) IA IB) m
      fun k m' ↦ ∃ cD' cC',
      (∀ j < N, Holds m' (R0 + 1 + j)
        ((orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).1.getD j 0)) ∧
      DictRep38 (nsDictS38 n t g b) m' (orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).2.1
        cD' cC' ∧
      NsBudget38 b (Q + 3 * (orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).2.2) cD' cC'
        (orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).2.1 ∧
      Only (OrWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b) R0 N) m m' ∧
      k ≤ 130 * N + (2100 * b + 960) * (orRun38 H (ord.map fun c ↦ (ia c, ib c)) st).2.2 + 3 := by
  set rs := ord.map fun c ↦ (ia c, ib c) with hrs
  set qs : List Call := ord.map fun c ↦ ⟨A c, B c⟩ with hqs
  have hF : List.Forall₂ (fun ab (q : Call) ↦ q ∈ P ∧ Rep st.dict H 0 ab.1 (blk q.v H 0) ∧
      Rep st.dict H 0 ab.2 (blk q.w H 0)) rs qs := by
    rw [hrs, hqs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun c hc ↦ (hreq c hc).2
  have hlr : rs.length = N := by rw [hrs, List.length_map, hl]
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, z, es, ei, er⟩ := opNum38 hn ht hg hb hH
  obtain ⟨-, -, -, -, -, -, -, -, -, top⟩ := nsNum38 hn ht hg hb.2
  have hb2 := hb.2
  have eC : nsR38 n t g b = nsBase38 n t g + 2 * zz38 n + 9 * b + 66 := rfl
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  have hH0 : H < 2 ^ wordWidth 96 n := by
    have := Nat.lt_two_pow_self (n := H)
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show H ≤ wordWidth 96 n by omega)
    omega
  have nWr : ∀ x, x < nsBase38 n t g → ¬ Wr38 (nsDictS38 n t g b) (nsW38 n t g) x := by
    intro x hx h
    simp only [Wr38, nsDictS38, eW] at h
    omega
  have nWrC : ∀ i, i < 12 → ¬ Wr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b + i) := by
    intro i hi h
    simp only [Wr38, nsDictS38, eW, eC] at h
    omega
  have nWrO : ∀ x, nsBase38 n t g + stride38 n ≤ x → ¬ Wr38 (nsDictS38 n t g b) (nsW38 n t g) x := by
    intro x hx h
    simp only [Wr38, nsDictS38, eW, ei, er] at h
    omega
  have nOr : ∀ x, x < R0 + 1 → ¬ OrWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b) R0 N x :=
    fun x hx h ↦ by
      rcases h with h | h | h
      · exact nWr x (by omega) h
      · omega
      · omega
  have nOrU : ∀ x, nsBase38 n t g + stride38 n ≤ x →
      ¬ OrWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b) R0 N x := fun x hx h ↦ by
    rcases h with h | h | h
    · exact nWrO x hx h
    · omega
    · omega
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun j m' ↦ j ≤ N ∧ Holds m' (nsR38 n t g b) (N - j) ∧
      Holds m' (nsR38 n t g b + 2) (R0 + 1 + j) ∧ Holds m' (nsR38 n t g b + 6) (OU + j) ∧
      (∃ cD' cC', DictRep38 (nsDictS38 n t g b) m' (orRun38 H (rs.take j) st).2.1 cD' cC' ∧
        NsBudget38 b (Q + 3 * (orRun38 H (rs.take j) st).2.2) cD' cC'
          (orRun38 H (rs.take j) st).2.1) ∧
      (∀ i < j, Holds m' (R0 + 1 + i) ((orRun38 H (rs.take j) st).1.getD i 0)) ∧
      Only (OrWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b) R0 N) m m')
    (fun j ↦ N - j)
    (fun j ↦ 130 * (N - j) + (2100 * b + 960) *
      (orRun38 H (rs.drop j) (orRun38 H (rs.take j) st).2.1).2.2)
    (by omega) ?_ ?_ (g := 0) ?_) ?_
  · rintro j m' ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro j m1 v ⟨i1, i2, i3, i4, ⟨cD1, cC1, rep1, bud1⟩, i6, i7⟩ hv hz
    have hj : j < N := by
      by_contra hc
      have h0 : N - j = 0 := by omega
      rw [h0] at i2
      unfold Holds at i2
      rw [hv] at i2
      exact hz (Value.word.inj (Option.some.inj i2))
    have hjo : j < ord.length := by omega
    set c := ord.getD j 0 with hc
    have hcm : c ∈ ord := by
      rw [hc, List.getD_eq_getElem _ _ hjo]; exact List.getElem_mem hjo
    obtain ⟨hcN, -, hA, hB⟩ := hreq c hcm
    obtain ⟨gj, xj, -, -⟩ := orRun38_spec H (rs.take j) (qs.take j) st good (List.forall₂_take j hF)
    set Sj := orRun38 H (rs.take j) st with hSj
    have hA' := rep_mono xj.dict.subset hA
    have hB' := rep_mono xj.dict.subset hB
    set Rr := orRec H 0 (ia c) (ib c) Sj.2.1 with hRr
    have eS : orRun38 H (rs.take (j + 1)) st = (Sj.1 ++ [Rr.out], Rr.st, Sj.2.2 + Rr.cnt) := by
      rw [hrs, take_map_succ hjo, ← hrs, orRun38_append, ← hSj]
      rfl
    have eD : orRun38 H (rs.drop j) Sj.2.1 = (Rr.out :: (orRun38 H (rs.drop (j + 1)) Rr.st).1,
        (orRun38 H (rs.drop (j + 1)) Rr.st).2.1,
        Rr.cnt + (orRun38 H (rs.drop (j + 1)) Rr.st).2.2) := by
      rw [hrs, drop_map_eq hjo, ← hrs]
      rfl
    have eT : (orRun38 H rs st).2.2 = Sj.2.2 + (orRun38 H (rs.drop j) Sj.2.1).2.2 := by
      conv_lhs => rw [← List.take_append_drop j rs]
      rw [orRun38_append]
    have hQj : Q + 3 * Sj.2.2 + 3 * Rr.cnt ≤ 3 * zz38 n ^ 6 := by
      rw [eD] at eT; simp only at eT; omega
    have lenS : Sj.1.length = j := by
      rw [hSj, orRun38_length, List.length_take]; omega

    have rOU : Holds m1 (OU + j) c := by
      refine (i7 _ (by omega) (nOrU _ (by omega))).trans ?_
      have := oU j hjo
      rw [← hc] at this
      exact this
    have rIA : Holds m1 (IA + c) (ia c) :=
      (i7 _ (by omega) (nOr _ (by omega))).trans (aI c hcm)
    have rIB : Holds m1 (IB + c) (ib c) :=
      (i7 _ (by omega) (nOr _ (by omega))).trans (bI c hcm)
    unfold orBody38
    mstep derefWordCell_spec (v := BitVec.ofNat _ c) i4 (by rw [Nat.add_zero]; exact rOU)
    mstep addConstCell_spec (a := c) (by hread)
    mstep derefWordCell_spec (v := BitVec.ofNat _ (ia c)) (by hread)
      (by rw [show c + IA + 0 = IA + c by omega]; hread)
    mstep addConstCell_spec (a := c) (by hread)
    mstep derefWordCell_spec (v := BitVec.ofNat _ (ib c)) (by hread)
      (by rw [show c + IB + 0 = IB + c by omega]; hread)
    mstep storeConstCell_spec
    mstep storeConstCell_spec
    refine MemSpec.bind (nsSOrRec38_spec hn ht hg hb hH
      (dictRep38_congrNs ok rep1 fun a fa ho ↦ ?_) gj bud1 hA' hB' (by omega)
      (by hread) (by hread) (by hread) (by hread)) ?_
    · simp only [OwnedNs38, nsDictS38, ei] at ho
      simp (disch := omega) only [cellUpdate_other]
    rintro k8 m8 ⟨cD2, cC2, out, rep3, bud3, only3, cost3⟩
    rw [← hRr] at out rep3 bud3 cost3
    have rd8 : ∀ i, i < 12 → i ≠ 8 → i ≠ 9 →
        m8 (BitVec.ofNat _ (nsR38 n t g b + i)) = m1 (BitVec.ofNat _ (nsR38 n t g b + i)) :=
      fun i hi h8 h9 ↦ by
        rw [only3 _ (by omega) (nWrC i hi)]
        simp (disch := omega) only [cellUpdate_other]
    mstep storeWordDeref_spec (p := R0 + 1 + j) out ((rd8 2 (by omega) (by omega) (by omega)).trans i3)
    mstep addConstCell_spec (a := R0 + 1 + j)
      (by have := (rd8 2 (by omega) (by omega) (by omega)).trans i3; hread)
    mstep addConstCell_spec (a := OU + j)
      (by have := (rd8 6 (by omega) (by omega) (by omega)).trans i4; hread)
    mlast subConstCell_spec (a := N - j)
      (by have := (rd8 0 (by omega) (by omega) (by omega)).trans i2; hread)
    refine ⟨j + 1, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [show N - (j + 1) = N - j - 1 by omega]; hread
    · rw [show R0 + 1 + (j + 1) = R0 + 1 + j + 1 by ring]; hread
    · rw [show OU + (j + 1) = OU + j + 1 by ring]; hread
    · rw [eS]
      refine ⟨cD2, cC2, dictRep38_congrNs ok rep3 fun a fa ho ↦ ?_, ?_⟩
      · simp only [OwnedNs38, nsDictS38, ei] at ho
        simp (disch := omega) only [cellUpdate_other]
      · rw [show Q + 3 * (Sj.2.2 + Rr.cnt) = Q + 3 * Sj.2.2 + 3 * Rr.cnt by ring]; exact bud3
    · intro i hi
      rw [eS]
      simp only
      by_cases hij : i = j
      · subst hij
        rw [List.getD_append_right _ _ _ _ (by omega), lenS, Nat.sub_self]
        show Holds _ (R0 + 1 + i) Rr.out
        rw [show R0 + 1 + i = R0 + 1 + i + 0 by rfl]
        hread
      · rw [List.getD_append _ _ _ _ (by omega)]
        have := i6 i (by omega)
        have h8 : Holds m8 (R0 + 1 + i) (Sj.1.getD i 0) := by
          refine (only3 _ (by omega) (nWr _ (by omega))).trans ?_
          hread
        hread
    · refine i7.trans (Only.trans ?_ (Only.trans (only3.mono fun _ h ↦ Or.inl h) ?_))
      · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd
          (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
          first | omega | (unfold OrWr38; omega) | (left; simp only [Wr38, nsDictS38, eW]; omega)
      · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
          first | omega | (unfold OrWr38; omega)
    · rw [eD]
      simp only
      rw [eS]
      simp only
      have := Nat.mul_add (2100 * b + 960) Rr.cnt (orRun38 H (rs.drop (j + 1)) Rr.st).2.2
      omega
  · refine ⟨by omega, by simpa using c0, by simpa using c2, by simpa using c6, ?_,
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), Only.refl _ _⟩
    simp only [List.take_zero, orRun38_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨cD, cC, rep, bud⟩
  · rintro k m' ⟨j, ⟨i1, i2, -, -, ⟨cD', cC', rep', bud'⟩, i6, i7⟩, hz, hk⟩
    have : N - j = 0 := holds_zero38 i2 hz (by omega)
    obtain rfl : j = N := by omega
    have htk : rs.take j = rs := List.take_of_length_le (by omega)
    rw [htk] at rep' bud' i6
    simp only [List.take_zero, List.drop_zero, orRun38_nil, Nat.sub_zero] at hk
    exact ⟨cD', cC', i6, rep', bud', i7, by omega⟩

end OrLoop

@[expose] public def InWsR38 (n X len : ℕ) : Prop :=
  wsBase38 n ≤ X ∧ X + len < segBase n (wsSeg38 + 1)

@[expose] public def srcSt38 (n t g b H N E nE O I : ℕ) : Stmt :=
  .seq (storeConstCell N (nsR38 n t g b))
  (.seq (storeConstCell 0 (nsR38 n t g b + 1))
  (.seq (storeConstCell E (nsR38 n t g b + 2))
  (.seq (storeConstCell (E + 2 * nE) (nsR38 n t g b + 3))
  (.seq (storeConstCell 0 (nsR38 n t g b + 4))
  (.seq (storeConstCell O (nsR38 n t g b + 6))
  (.seq (srcIds38M (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (nsV38 n t g) (nsG38 n t g) H
      (nsR38 n t g b) I)
  (.seq (storeConstCell nE (nsR38 n t g b))
  (.seq (storeConstCell E (nsR38 n t g b + 2)) (clr38 (nsV38 n t g) (nsR38 n t g b))))))))))

public theorem srcSt38_realFree (n t g b H N E nE O I : ℕ) :
    (srcSt38 n t g b H N E nE O I).RealFree = true := rfl

section Src
variable {n t g b : ℕ}

set_option maxHeartbeats 8000000 in

public theorem srcSt38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {N E O I : ℕ} {ev : List (ℕ × ℕ)} {cs : List ℕ}
    (perm : cs.Perm (List.range N)) (wE : InWsR38 n E (2 * ev.length)) (wO : InWsR38 n O N)
    (hI : I + N ≤ nsBase38 n t g) (hs : ev.Pairwise EvLt) (hrow : ∀ e ∈ ev, e.2 < 2 ^ H)
    (hpos : ∀ e ∈ ev, e.1 < 2 ^ wordWidth 96 n)
    {st0 : PState} {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (arr : EvArr m E ev)
    (ord : OrdArr m O cs) (rep : DictRep38 (nsDictS38 n t g b) m st0 cD cC)
    (wf : WF st0.dict st0.fresh) (bud : NsBudget38 b Q cD cC st0)
    (hQ : Q + 3 * (srcIds38 H ev 0 cs 0 st0).2.2 ≤ 3 * zz38 n ^ 6)
    (vZ : ∀ r < 2 ^ H, Holds m (nsV38 n t g + r) 0) :
    MemSpec (srcSt38 n t g b H N E ev.length O I) m fun k m' ↦ ∃ cD',
      (∀ c ∈ cs, Holds m' (I + c) (look38 (srcIds38 H ev 0 cs 0 st0).1 c)) ∧
      DictRep38 (nsDictS38 n t g b) m' (srcIds38 H ev 0 cs 0 st0).2.1 cD' cC ∧
      NsBudget38 b (Q + 3 * (srcIds38 H ev 0 cs 0 st0).2.2) cD' cC
        (srcIds38 H ev 0 cs 0 st0).2.1 ∧
      (∀ r < 2 ^ H, Holds m' (nsV38 n t g + r) 0) ∧
      Only (fun x ↦ InNs38 n t g x ∨ (I ≤ x ∧ x < I + N)) m m' ∧
      k ≤ 170 * N + 129 * ev.length + 40 * (H * ev.length) +
        (1044 * b + 900) * (srcIds38 H ev 0 cs 0 st0).2.2 + 30 := by
  have hl : cs.length = N := by simpa using perm.length_eq
  have nd : cs.Nodup := perm.nodup_iff.2 List.nodup_range
  have hcs : ∀ c ∈ cs, c < cs.length := fun c hc ↦ by
    rw [hl]; exact List.mem_range.1 (perm.subset hc)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, z, es, ei, er⟩ := opNum38 hn ht hg hb hH
  have eC : nsR38 n t g b = nsBase38 n t g + 2 * zz38 n + 9 * b + 66 := rfl
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  obtain ⟨we1, we2⟩ := wE
  obtain ⟨wo1, wo2⟩ := wO
  have ok := nsDictS38_ok hn ht hg hb
  have hb2 := hb.2
  have hH0 : 0 < 2 ^ H := Nat.two_pow_pos H
  have inC : ∀ x, nsBase38 n t g ≤ x → x < nsR38 n t g b + 12 → InNs38 n t g x :=
    fun x h1 h2 ↦ nsHead38_in hn h1 (by omega)
  unfold srcSt38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (nsSrcIds38_spec (s := 0) (a0 := 0) (ev := ev) (evAll := ev) (E := E)
    (O := O) (I := I) (cs := cs) hn ht hg hb hH
    (by unfold NsOut38; right; rw [es]; omega) (by unfold NsOut38; right; rw [es]; omega)
    (by unfold NsOut38; left; omega) (by omega) (by omega) (by omega) (by left; omega)
    (by left; omega) hs (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ rfl) hrow hpos (by omega) nd hcs
    (fun i hi ↦ ⟨by have := (arr i hi).1; hread, by have := (arr i hi).2; hread⟩)
    (fun i hi ↦ by have := ord i hi; hread) (by rw [hl]; hread) (by hread) (by hread) (by hread) (by hread) (by hread)
    (dictRep38_congrNs ok rep fun a fa ho ↦ ?_) wf
    (by rw [pre_zero38, blk_false]; exact rep_zero _ _ _) bud hQ
    (fun r hr ↦ by rw [pre_zero38]; have := vZ r hr; simp only [Bool.false_eq_true, ite_false]; hread))
    ?_
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    simp (disch := omega) only [cellUpdate_other]
  rintro k1 m1 ⟨cD', a', h1, h2, h3, -, -, -, -, -, h9, h10, h11, -⟩
  rw [Nat.zero_add] at h9
  rw [hl] at h10
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  have nW1 : ∀ x, nsBase38 n t g + stride38 n ≤ x → ¬ (InNs38 n t g x ∨ (I ≤ x ∧ x < I + N)) :=
    fun x hx h ↦ by unfold InNs38 at h; omega
  refine MemSpec.mono (clr38_spec (H := H) (v0 := pre ev cs.length) (V := nsV38 n t g)
    (C := nsR38 n t g b) (E := E) (ev := ev) (by omega) (by omega)
    (by right; omega) (by omega) hrow (fun i hi ↦ ⟨?_, ?_⟩) (by hread) (by hread)
    (fun r hr ↦ by have := h9 r hr; hread)) ?_
  · have := (h10 _ (by omega) (nW1 (E + 2 * i) (by rw [es]; omega))).trans
      (show Holds _ (E + 2 * i) _ by have := (arr i hi).1; hread)
    hread
  · have := (h10 _ (by omega) (nW1 (E + 2 * i + 1) (by rw [es]; omega))).trans
      (show Holds _ (E + 2 * i + 1) _ by have := (arr i hi).2; hread)
    hread
  rintro k2 m2 ⟨c1, c2, c3⟩
  refine ⟨cD', fun c hc ↦ ?_, dictRep38_congrNs ok h2 fun a fa ho ↦ ?_, h3,
    fun r hr ↦ ?_, ?_, by omega⟩
  · have hc' : c < N := by rw [← hl]; exact hcs c hc
    refine (c2 _ (by omega) fun hw ↦ by unfold ClrWr38 at hw; omega).trans ?_
    have := h1 c hc; hread
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    rw [c2 a fa (by unfold ClrWr38; omega)]
    simp (disch := omega) only [cellUpdate_other]
  · have := c1 r hr
    have e0 : clrV (pre ev cs.length) (ev.map Prod.snd) r = 0 := by
      unfold clrV
      split_ifs with h1 h2
      · rfl
      · exact absurd (pre_mem38 h2) h1
      · rfl
    rwa [e0] at this
  · refine Only.trans ?_ (Only.trans (h10.mono fun x h ↦ h) (Only.trans ?_ (c2.mono fun x h ↦ ?_)))
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_)
        ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;> first | omega | exact Or.inl (inC _ (by omega) (by omega))
    · refine Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_ <;>
        first | omega | exact Or.inl (inC _ (by omega) (by omega))
    · left
      unfold ClrWr38 at h
      exact inC _ (by omega) (by omega)

end Src

@[expose] public def opIA38 (n : ℕ) : ℕ := segBase n arenaSeg38

@[expose] public def opIB38 (n N : ℕ) : ℕ := segBase n arenaSeg38 + N

@[expose] public def opR038 (n N : ℕ) : ℕ := segBase n arenaSeg38 + 2 * N

@[expose] public def opO38 (n N : ℕ) : ℕ := segBase n arenaSeg38 + 3 * N + 2

@[expose] public def denseOp38M (n t g b H N EA nA EB nB OA OB OU : ℕ) : Stmt :=
  .seq (srcSt38 n t g b H N EA nA OA (opIA38 n))
  (.seq (srcSt38 n t g b H N EB nB OB (opIB38 n N))
  (.seq (storeConstCell 0 (opR038 n N))
  (.seq (storeConstCell 0 (opR038 n N + N + 1))
  (.seq (storeConstCell N (nsR38 n t g b))
  (.seq (storeConstCell (opR038 n N + 1) (nsR38 n t g b + 2))
  (.seq (storeConstCell OU (nsR38 n t g b + 6))
  (.seq (orLoop38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) H (nsR38 n t g b) (opIA38 n)
      (opIB38 n N))
  (.seq (storeConstCell (N + 1) (nsW38 n t g + 11))
  (.seq (storeConstCell 0 (nsW38 n t g + 2))
    (descAll38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (opO38 n N) (opR038 n N) H))))))))))

public theorem denseOp38M_realFree (n t g b H N EA nA EB nB OA OB OU : ℕ) :
    (denseOp38M n t g b H N EA nA EB nB OA OB OU).RealFree = true := rfl

@[expose] public def opCost38 (b H N nA nB wA wB wO wD : ℕ) : ℕ :=
  570 * N + 129 * (nA + nB) + 40 * (H * (nA + nB)) + (1044 * b + 900) * (wA + wB) +
    (2100 * b + 960) * wO + 225 * wD + 200

public structure OpIn38 (n : ℕ) (q : DenseReq38) (EA EB OA OB OU : ℕ) : Prop where
  wA : InWsR38 n EA (2 * q.evA.length)
  wB : InWsR38 n EB (2 * q.evB.length)
  oA : InWsR38 n OA q.N
  oB : InWsR38 n OB q.N
  oU : InWsR38 n OU q.N
  sA : q.evA.Pairwise EvLt
  sB : q.evB.Pairwise EvLt
  rA : ∀ e ∈ q.evA, e.2 < 2 ^ q.H ∧ e.1 < 2 ^ wordWidth 96 n
  rB : ∀ e ∈ q.evB, e.2 < 2 ^ q.H ∧ e.1 < 2 ^ wordWidth 96 n
  fit : 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H ≤ stride38 n

public structure OpMem38 {w : ℕ} (m : Mem w) (n t g : ℕ) (q : DenseReq38) (EA EB OA OB OU : ℕ) :
    Prop where
  eA : EvArr m EA q.evA
  eB : EvArr m EB q.evB
  oA : OrdArr m OA q.ordA
  oB : OrdArr m OB q.ordB
  oU : OrdArr m OU q.ordU
  vZ : ∀ r < 2 ^ q.H, Holds m (nsV38 n t g + r) 0

theorem forall₂_left {α β : Type} {R : α → β → Prop} {Pr : α → Prop}
    (h : ∀ a b, R a b → Pr a) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, Pr a
  | _, _, .nil => by simp
  | _, _, .cons hr hf => by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h _ _ hr
    · exact forall₂_left h hf a ha

theorem ids_getD {outs : List ℕ} {N i : ℕ} (hl : outs.length = N) (hi : i < N + 2) :
    (0 :: (outs ++ [0])).getD i 0 = if i = 0 ∨ i = N + 1 then 0 else outs.getD (i - 1) 0 := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_sub_cancel]
    by_cases h : i = N
    · subst h; rw [List.getD_append_right _ _ _ _ (by omega), hl]; simp
    · rw [List.getD_append _ _ _ _ (by omega)]; simp [h]

section Main
variable {n t g b : ℕ}

set_option maxHeartbeats 40000000 in

public theorem denseOp38M_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpIn38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    MemSpec (denseOp38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦ ∃ cD' cC',
      (∀ j < q.N + 2, Holds m' (opR038 n q.N + j) ((0 :: ((denseOp38 q st).outs ++ [0])).getD j 0)) ∧
      (∀ j < (denseOp38 q st).rows.flatten.length,
        Holds m' (opO38 n q.N + j) ((denseOp38 q st).rows.flatten.getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) (denseOp38 q st).rows.flatten.length ∧
      DictRep38 (nsDictS38 n t g b) m' (denseOp38 q st).st cD' cC' ∧
      Good P (denseOp38 q st).st ∧
      NsBudget38 b (Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB +
        (denseOp38 q st).workOr)) cD' cC' (denseOp38 q st).st ∧
      (∀ r < 2 ^ q.H, Holds m' (nsV38 n t g + r) 0) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc := by
  obtain ⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨oa1, oa2⟩, ⟨ob1, ob2⟩, ⟨ou1, ou2⟩, sAs, sBs, rAs, rBs, fit⟩ := inp
  obtain ⟨arA, arB, orA, orB, orU, vZ⟩ := mem
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have lA : q.ordA.length = q.N := by simpa using hok.permA.length_eq
  have lB : q.ordB.length = q.N := by simpa using hok.permB.length_eq
  have memA : ∀ c ∈ q.ordU, c ∈ q.ordA := fun c hc ↦ hok.permA.mem_iff.2 (hok.permU.mem_iff.1 hc)
  have memB : ∀ c ∈ q.ordU, c ∈ q.ordB := fun c hc ↦ hok.permB.mem_iff.2 (hok.permU.mem_iff.1 hc)

  have ha0 : ∀ ev : List (ℕ × ℕ), ∀ s : PState, Rep s.dict q.H 0 0 (blk (pre ev 0) q.H 0) :=
    fun ev s ↦ by rw [pre_zero38, blk_false]; exact rep_zero _ _ _
  obtain ⟨wA, xA, cA, fA, rA, -⟩ := srcIds38_spec q.H q.evA A q.ordA 0 0 st good.wf (ha0 _ _)
    (fun j hj i hi ↦ by rw [Nat.zero_add]; exact hok.evA j hj i hi)
  set sA := srcIds38 q.H q.evA 0 q.ordA 0 st with hsA
  obtain ⟨wB, xB, cB, fB, rB, -⟩ := srcIds38_spec q.H q.evB B q.ordB 0 0 sA.2.1 wA (ha0 _ _)
    (fun j hj i hi ↦ by rw [Nat.zero_add]; exact hok.evB j hj i hi)
  set sB := srcIds38 q.H q.evB 0 q.ordB 0 sA.2.1 with hsB
  have gB : Good P sB.2.1 := good_of_dict38 good wB (xA.trans xB).dict.subset (cB.trans cA)
  have hreq : ∀ c ∈ q.ordU, c < q.N ∧ (⟨A c, B c⟩ : Call) ∈ P ∧
      Rep sB.2.1.dict q.H 0 (look38 sA.1 c) (blk (A c) q.H 0) ∧
      Rep sB.2.1.dict q.H 0 (look38 sB.1 c) (blk (B c) q.H 0) := fun c hc ↦
    ⟨List.mem_range.1 (hok.permU.subset hc), hP c hc,
      look38_mem (Pr := fun c a ↦ Rep sB.2.1.dict q.H 0 a (blk (A c) q.H 0))
        (fun x hx ↦ rep_mono xB.dict.subset (rA x hx)) (by rw [fA]; exact memA c hc),
      look38_mem (Pr := fun c a ↦ Rep sB.2.1.dict q.H 0 a (blk (B c) q.H 0)) rB
        (by rw [fB]; exact memB c hc)⟩
  set reqs := q.ordU.map fun c ↦ (look38 sA.1 c, look38 sB.1 c) with hreqs
  set o := orRun38 q.H reqs sB.2.1 with ho
  set ids := 0 :: (o.1 ++ [0]) with hids
  set dd := outRows38 o.2.1.dict q.H ids with hdd
  have eD : denseOp38 q st = ⟨sA.1, sB.1, reqs, o.1, dd.1, o.2.1, sA.2.2, sB.2.2, o.2.2, dd.2⟩ :=
    rfl
  obtain ⟨gF, -, -, -, -, -, -, -, -, hout, hrows, -⟩ := denseOp38_spec q A B st hok hP good
  rw [eD] at hQ hout hrows gF ⊢
  simp only at hQ hout hrows gF ⊢
  have lO : o.1.length = q.N := by rw [ho, orRun38_length, hreqs, List.length_map, lU]
  obtain ⟨eR, eV⟩ := outRows38_flat o.2.1.dict q.H ids
  rw [← hdd] at eR eV
  have hlenR : dd.1.flatten.length ≤ (q.N + 1) * 2 ^ q.H := by
    have := adjChg38_len q.H (zcol :: (ucols38 q A B ++ [zcol]))
    rw [← hrows] at this
    simpa [ucols38, lU] using this

  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, z, es, ei, er⟩ := opNum38 hn ht hg hb hH
  obtain ⟨-, -, -, -, -, -, -, -, -, top⟩ := nsNum38 hn ht hg hb.2
  have ok := nsDictS38_ok hn ht hg hb
  have hb2 := hb.2
  have hH0 : 0 < 2 ^ q.H := Nat.two_pow_pos q.H
  have hcap : q.N + 1 ≤ (q.N + 1) * 2 ^ q.H := Nat.le_mul_of_pos_right _ hH0
  set hd := segBase n arenaSeg38 with hhd
  have eC : nsR38 n t g b = nsBase38 n t g + 2 * zz38 n + 9 * b + 66 := rfl
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  have eV0 : nsV38 n t g = nsBase38 n t g := rfl
  have eIA : opIA38 n = hd := rfl
  have eIB : opIB38 n q.N = hd + q.N := rfl
  have eR0 : opR038 n q.N = hd + 2 * q.N := rfl
  have eO : opO38 n q.N = hd + 3 * q.N + 2 := rfl
  rw [es] at fit
  have inC : ∀ x, nsBase38 n t g ≤ x → x < nsR38 n t g b + 12 → InNs38 n t g x :=
    fun x h1 h2 ↦ nsHead38_in hn h1 (by omega)
  have outNs : ∀ x, x < nsBase38 n t g → ¬ InNs38 n t g x := fun x hx h ↦ by unfold InNs38 at h; omega
  have outNs' : ∀ x, wsBase38 n ≤ x → ¬ InNs38 n t g x := fun x hx h ↦ by
    unfold InNs38 at h; rw [es] at h; omega
  have inH : ∀ x, hd ≤ x → x < hd + zz38 n ^ 16 → InHeader38 n x := fun x h1 h2 ↦ by
    unfold InHeader38; rw [es]; exact ⟨h1, h2⟩
  unfold denseOp38M

  refine MemSpec.bind (srcSt38_spec (N := q.N) (E := EA) (O := OA) (I := opIA38 n) hn ht hg hb hH
    hok.permA ⟨wa1, wa2⟩ ⟨oa1, oa2⟩ (by omega) sAs (fun e he ↦ (rAs e he).1)
    (fun e he ↦ (rAs e he).2) arA orA rep good.wf bud (by rw [← hsA]; omega) vZ) ?_
  rintro k1 m1 ⟨cD1, a1, rep1, bud1, v1, f1, c1⟩
  rw [← hsA] at a1 rep1 bud1 c1
  have t1 : ∀ x, x < 2 ^ wordWidth 96 n → wsBase38 n ≤ x → m1 (BitVec.ofNat _ x) = m (BitVec.ofNat _ x) :=
    fun x fx hx ↦ f1 x fx fun h ↦ by rcases h with h | h; exact outNs' x hx h; omega

  refine MemSpec.bind (srcSt38_spec (N := q.N) (E := EB) (O := OB) (I := opIB38 n q.N) hn ht hg hb
    hH hok.permB ⟨wb1, wb2⟩ ⟨ob1, ob2⟩ (by omega) sBs (fun e he ↦ (rBs e he).1)
    (fun e he ↦ (rBs e he).2)
    (fun i hi ↦ ⟨(t1 _ (by omega) (by omega)).trans (arB i hi).1,
      (t1 _ (by omega) (by omega)).trans (arB i hi).2⟩)
    (fun i hi ↦ (t1 _ (by omega) (by omega)).trans (orB i hi)) rep1 wA bud1
    (by rw [← hsB]; omega) v1) ?_
  rintro k2 m2 ⟨cD2, b2, rep2, bud2, v2, f2, c2⟩
  rw [← hsB] at b2 rep2 bud2 c2
  have t2 : ∀ x, x < 2 ^ wordWidth 96 n → (x < hd + q.N ∨ wsBase38 n ≤ x) →
      m2 (BitVec.ofNat _ x) = m1 (BitVec.ofNat _ x) := fun x fx hx ↦ f2 x fx fun h ↦ by
    rcases h with h | h
    · rcases hx with hx | hx
      · exact outNs x (by omega) h
      · exact outNs' x hx h
    · omega

  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (orLoop38_spec (N := q.N) (IA := opIA38 n) (IB := opIB38 n q.N) (OU := OU)
    (R0 := opR038 n q.N) (ord := q.ordU) (ia := look38 sA.1) (ib := look38 sB.1) (A := A) (B := B)
    hn ht hg hb hH lU (by omega) (by rw [es]; omega) hreq gB
    (dictRep38_congrNs ok rep2 fun a fa ho ↦ ?_) bud2 (by rw [← hreqs, ← ho]; omega)
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun i hi ↦ ?_) (by hread) (by hread) (by hread)) ?_
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    simp (disch := omega) only [cellUpdate_other]
  · have hcN := (hreq c hc).1
    have := (t2 _ (by omega) (by omega)).trans (a1 c (memA c hc))
    hread
  · have hcN := (hreq c hc).1
    have := b2 c (memB c hc)
    hread
  · have := (t2 _ (by omega) (by omega)).trans ((t1 _ (by omega) (by omega)).trans (orU i hi))
    hread
  rintro k3 m3 ⟨cD3, cC3, o3, rep3, bud3, f3, c3⟩
  rw [← hreqs, ← ho] at o3 rep3 bud3 c3
  have nOr : ∀ x, (x < opR038 n q.N + 1 ∨ opR038 n q.N + 1 + q.N ≤ x) → x < nsBase38 n t g →
      ¬ OrWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsR38 n t g b) (opR038 n q.N) q.N x :=
    fun x h1 h2 h ↦ by
      rcases h with h | h | h
      · simp only [Wr38, nsDictS38, eW] at h; omega
      · omega
      · omega
  mstep storeConstCell_spec
  mstep storeConstCell_spec

  have hR0 : ∀ i < q.N + 2, Holds (cellUpdate (cellUpdate m3 (nsW38 n t g + 11)
      (.word (BitVec.ofNat _ (q.N + 1)))) (nsW38 n t g + 2) (.word (BitVec.ofNat _ 0)))
      (opR038 n q.N + i) (ids.getD i 0) := by
    intro i hi
    rw [hids, ids_getD lO hi]
    split_ifs with h0
    · rcases h0 with rfl | rfl
      · have h := f3 (opR038 n q.N) (by omega) (nOr _ (by omega) (by omega))
        have : Holds m3 (opR038 n q.N) 0 := h.trans (by hread)
        rw [Nat.add_zero]; hread
      · have h := f3 (opR038 n q.N + q.N + 1) (by omega) (nOr _ (by omega) (by omega))
        have : Holds m3 (opR038 n q.N + q.N + 1) 0 := h.trans (by hread)
        rw [show opR038 n q.N + (q.N + 1) = opR038 n q.N + q.N + 1 by ring]; hread
    · have := o3 (i - 1) (by omega)
      rw [show opR038 n q.N + i = opR038 n q.N + 1 + (i - 1) by omega]
      hread

  have lay : AllLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H
      (opO38 n q.N) ((q.N + 1) * 2 ^ q.H) (opR038 n q.N) (q.N + 1 + 1) :=
    ⟨⟨ok, by omega, by simp only [nsS38, eW]; omega, by simp only [nsS38, nsDictS38]; omega,
      n6⟩, by simp only [nsS38, eW]; omega, by omega⟩
  have hid : ∀ a ∈ ids, RepOK o.2.1.dict q.H 0 a := by
    intro a ha
    rw [hids, List.mem_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | rfl
    · exact ⟨_, rep_zero _ _ _⟩
    · exact forall₂_left (fun u c h ↦ ⟨_, h.1⟩) hout a ha
    · exact ⟨_, rep_zero _ _ _⟩
  have hlen : ids.length = q.N + 1 + 1 := by simp [hids, lO]
  refine MemSpec.mono (descAll38_spec (o0 := 0) lay
    (dictRep38_congrNs ok rep3 fun a fa ho ↦ ?_) gF.wf hlen hid
    (fun i hi ↦ by rw [← List.getD_eq_getElem _ 0]; exact hR0 i (by omega))
    (by rw [← eR]; omega) (by hread) (by hread)) ?_
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    simp (disch := omega) only [cellUpdate_other]
  rintro k4 m4 ⟨d1, -, d3, d4, d5, d6⟩
  rw [← eR, ← eV] at *
  have nAll : ∀ x, x < opO38 n q.N → x < nsBase38 n t g →
      ¬ AllWr (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H (opO38 n q.N) 0
        dd.1.flatten.length x := fun x h1 h2 h ↦ by
    simp only [AllWr, DescWr, nsS38, nsDictS38, eW] at h; omega
  have nAllV : ∀ r < 2 ^ q.H, ¬ AllWr (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H
      (opO38 n q.N) 0 dd.1.flatten.length (nsV38 n t g + r) := fun r hr h ↦ by
    simp only [AllWr, DescWr, nsS38, nsDictS38, eW, eV0] at h; omega
  refine ⟨cD3, cC3, fun j hj ↦ ?_, fun j hj ↦ ?_, by simpa using d3, d4, gF, ?_, fun r hr ↦ ?_, ?_,
    ?_⟩
  · exact (d5 _ (by omega) (nAll _ (by omega) (by omega))).trans (hR0 j hj)
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using d1 j hj
  · rw [show Q + 3 * (sA.2.2 + sB.2.2 + o.2.2) = Q + 3 * sA.2.2 + 3 * sB.2.2 + 3 * o.2.2 by ring]
    exact bud3
  · refine (d5 _ (by simp only [eV0]; omega) (nAllV r hr)).trans ?_
    have := (f3 _ (by simp only [eV0]; omega) fun h ↦ by
      rcases h with h | h | h
      · simp only [Wr38, nsDictS38, eW] at h; omega
      · omega
      · omega).trans (show Holds _ (nsV38 n t g + r) 0 by have := v2 r hr; hread)
    hread
  · refine Only.trans (f1.mono fun x h ↦ ?_) (Only.trans (f2.mono fun x h ↦ ?_)
      (Only.trans ?_ (Only.trans (f3.mono fun x h ↦ ?_) (Only.trans ?_ (d5.mono fun x h ↦ ?_)))))
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (inH _ (by omega) (by omega))
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (inH _ (by omega) (by omega))
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_)
        ?_ ?_) ?_ ?_ <;> first | omega | exact Or.inl (inC _ (by omega) (by omega)) |
          exact Or.inr (inH _ (by omega) (by omega))
    · rcases h with h | h | h
      · exact Or.inl (nsWrW38_in hn ht hg hb2 h)
      · exact Or.inl (inC _ (by omega) (by omega))
      · exact Or.inr (inH _ (by omega) (by omega))
    · refine Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_ <;>
        first | omega | exact Or.inl (inC _ (by omega) (by omega))
    · simp only [AllWr, DescWr, nsS38, nsDictS38, eW] at h
      rcases h with ((h | h | h | h) | h)
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inr (inH _ (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
  · unfold opCost38
    have e1 := Nat.mul_add (1044 * b + 900) sA.2.2 sB.2.2
    have e2 := Nat.mul_add q.H q.evA.length q.evB.length
    omega

public theorem denseOp38M_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38}
    (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ} (inp : OpIn38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    SafeAtG U (denseOp38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m :=
  SafeAtG.of_realFree_memSpec (denseOp38M_realFree _ _ _ _ _ _ _ _ _ _ _ _ _)
    (denseOp38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ)

public theorem opCost38_le (b H N nA nB wA wB wO wD : ℕ) :
    opCost38 b H N nA nB wA wB wO wD ≤ 570 * N + 129 * (nA + nB) + 40 * (H * (nA + nB)) + 200 +
      (2100 * b + 960) * (wA + wB + wO + wD) := by
  unfold opCost38
  have h1 : (1044 * b + 900) * (wA + wB) ≤ (2100 * b + 960) * (wA + wB) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 225 * wD ≤ (2100 * b + 960) * wD := Nat.mul_le_mul_right _ (by omega)
  have e : (2100 * b + 960) * (wA + wB + wO + wD) =
      (2100 * b + 960) * (wA + wB) + (2100 * b + 960) * wO + (2100 * b + 960) * wD := by ring
  omega

public theorem adjChg38_flat_len (H : ℕ) : ∀ cols : List (ℕ → Bool),
    (adjChg38 H cols).flatten.length = hamAll H cols
  | [] => rfl
  | [_] => rfl
  | v :: w :: rest => by
    have ih := adjChg38_flat_len H (w :: rest)
    have e : adjChg38 H (v :: w :: rest) = chgRows H v w :: adjChg38 H (w :: rest) := rfl
    have e' : hamAll H (v :: w :: rest) = (chgRows H v w).length + hamAll H (w :: rest) := rfl
    rw [e, e', List.flatten_cons, List.length_append, ih]

set_option maxHeartbeats 4000000 in

public theorem denseOp38M_sem (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpIn38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    MemSpec (denseOp38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦ ∃ cD' cC',
      List.Forall₂ (fun u c ↦ dec (denseOp38 q st).st.dict q.H 0 u = blk (orV (A c) (B c)) q.H 0)
        (denseOp38 q st).outs q.ordU ∧
      (∀ j < q.N, Holds m' (opR038 n q.N + 1 + j) ((denseOp38 q st).outs.getD j 0)) ∧
      (∀ j < (adjChg38 q.H (zcol :: (ucols38 q A B ++ [zcol]))).flatten.length,
        Holds m' (opO38 n q.N + j)
          ((adjChg38 q.H (zcol :: (ucols38 q A B ++ [zcol]))).flatten.getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) (2 * LU38 q.H (ucols38 q A B)) ∧
      DictRep38 (nsDictS38 n t g b) m' (denseOp38 q st).st cD' cC' ∧
      Good P (denseOp38 q st).st ∧
      k + (2100 * b + 960) * (2 * st.cache.length) ≤
        570 * q.N + 129 * (q.evA.length + q.evB.length) +
          40 * (q.H * (q.evA.length + q.evB.length)) + 200 +
          (2100 * b + 960) * (4 * (q.N + 1 + (1 + 2 * q.H) * (q.evA.length + q.evB.length) +
            (1 + 2 * q.H) * (2 * LU38 q.H (ucols38 q A B))) +
            2 * (denseOp38 q st).st.cache.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hout, hrows, -⟩ := denseOp38_spec q A B st hok hP good
  have hW := denseOp38_work_le q A B st hok hP good
  have lO : (denseOp38 q st).outs.length = q.N := by
    rw [hout.length_eq]; simpa using hok.permU.length_eq
  refine MemSpec.mono (denseOp38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ) ?_
  rintro k m' ⟨cD', cC', h1, h2, h3, h4, h5, -, -, -, h9⟩
  rw [hrows] at h2 h3
  rw [adjChg38_flat_len, hamAll_sentinel_eq_two_LU38] at h3
  refine ⟨cD', cC', hout.imp fun _ _ h ↦ h.2, fun j hj ↦ ?_, h2, h3, h4, h5, ?_⟩
  · have := h1 (j + 1) (by omega)
    rw [ids_getD lO (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (j + 1 = 0 ∨ j + 1 = q.N + 1) by omega)),
      Nat.add_sub_cancel,
      show opR038 n q.N + (j + 1) = opR038 n q.N + 1 + j by ring] at this
    exact this
  · have c1 := opCost38_le b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
      (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc
    have c2 := Nat.mul_le_mul_left (2100 * b + 960) hW
    rw [Nat.mul_add (2100 * b + 960) ((denseOp38 q st).workA + (denseOp38 q st).workB +
      (denseOp38 q st).workOr + (denseOp38 q st).workDesc) (2 * st.cache.length)] at c2
    omega

end Main

public theorem nsSDictRep38_otherH {n t g t' g' b' : ℕ} (hn : 32 ≤ n) (hg : g < zz38 n)
    (ht' : t' < 36) (hg' : g' < zz38 n) (hb' : NsBits38 n b') (ne : (t, g) ≠ (t', g'))
    {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (f : Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m')
    (rep : DictRep38 (nsDictS38 n t' g' b') m st cD cC) :
    DictRep38 (nsDictS38 n t' g' b') m' st cD cC :=
  dictRep38_congrNs (nsDictS38_ok hn ht' hg' hb') rep fun a fa ho ↦ f a fa fun hw ↦ by
    have hin := nsSOwned38_inNs hn ht' hg' hb'.2 ho
    rcases hw with hw | hw
    · obtain ⟨e1, e2⟩ := inNs38_unique hg hg' hw hin
      exact ne (Prod.ext e1 e2)
    · obtain ⟨b1, -, -⟩ := nsBase38_bounds hn ht' hg'
      unfold InHeader38 at hw
      unfold InNs38 at hin
      omega

@[expose] public def colA38 (q : DenseReq38) (c : ℕ) : ℕ → Bool := pre q.evA (q.ordA.idxOf c + 1)

@[expose] public def colB38 (q : DenseReq38) (c : ℕ) : ℕ → Bool := pre q.evB (q.ordB.idxOf c + 1)

public theorem reqOK38_canon {q : DenseReq38} (pA : q.ordA.Perm (List.range q.N))
    (pB : q.ordB.Perm (List.range q.N)) (pU : q.ordU.Perm (List.range q.N)) :
    ReqOK38 q (colA38 q) (colB38 q) :=
  ⟨pA, pB, pU, fun j hj i _ ↦ by
    simp only [colA38, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      (pA.nodup_iff.2 List.nodup_range).idxOf_getElem j hj],
   fun j hj i _ ↦ by
    simp only [colB38, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      (pB.nodup_iff.2 List.nodup_range).idxOf_getElem j hj]⟩

theorem storeBlk38_spec' {w : ℕ} (vs : List ℕ) : ∀ (base v : ℕ) (m : Mem w),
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

theorem evArr_words {w : ℕ} {m : Mem w} {base off : ℕ} {L : List ℕ} {ev : List (ℕ × ℕ)}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + 2 * ev.length ≤ L.length)
    (he : ∀ t < ev.length, L.getD (off + 2 * t) 0 = (ev.getD t (0, 0)).1 ∧
      L.getD (off + 2 * t + 1) 0 = (ev.getD t (0, 0)).2) :
    EvArr m (base + off) ev := fun t ht ↦ by
  obtain ⟨e1, e2⟩ := he t ht
  refine ⟨?_, ?_⟩
  · rw [← e1, show base + off + 2 * t = base + (off + 2 * t) by ring]; exact hL _ (by omega)
  · rw [← e2, show base + off + 2 * t + 1 = base + (off + 2 * t + 1) by ring]; exact hL _ (by omega)

theorem ordArr_words {w : ℕ} {m : Mem w} {base off : ℕ} {L cs : List ℕ}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + cs.length ≤ L.length)
    (he : ∀ k < cs.length, L.getD (off + k) 0 = cs.getD k 0) : OrdArr m (base + off) cs :=
  fun k hk ↦ by rw [← he k hk, Nat.add_assoc]; exact hL _ (by omega)

@[expose] public def reqD38 : DenseReq38 :=
  ⟨2, 4, [0, 2, 1, 3], [1, 3, 0, 2], [0, 1, 2, 3], evDemo38,
    [(0, 0), (1, 0), (1, 2), (2, 1), (2, 2), (3, 1)]⟩

@[expose] public def opWords38 : List ℕ :=
  [0, 0, 1, 0, 2, 1, 3, 0, 3, 1,  0, 0, 1, 0, 1, 2, 2, 1, 2, 2, 3, 1,  0, 2, 1, 3,  1, 3, 0, 2,
    0, 1, 2, 3]

public theorem demo_op38 :
    (denseOp38 reqD38 PState.empty).outs = r1.outs ∧ r1.outs = [8, 8, 0, 9] ∧
    (denseOp38 reqD38 PState.empty).rows = r1.rows ∧
    r1.rows.flatten = [0, 1, 0, 1, 0, 2, 0, 2] ∧
    (denseOp38 reqD38 PState.empty).workA = 20 ∧ (denseOp38 reqD38 PState.empty).workB = 24 ∧
    (denseOp38 reqD38 PState.empty).workOr = 24 ∧ (denseOp38 reqD38 PState.empty).workDesc = 25 ∧
    ReqOK38 reqD38 A1 B1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

@[expose] public def opDemo38 (n t g : ℕ) : Stmt :=
  .seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeBlk38 (nsV38 n t g) 0 [0, 0, 0])
  (.seq (storeBlk38 (wsBase38 n) 0 opWords38.tail)
    (denseOp38M n t g (keyBits38 n) 2 4 (wsBase38 n) 5 (wsBase38 n + 10) 6 (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30))))

public theorem opDemo38_realFree (n t g : ℕ) : (opDemo38 n t g).RealFree = true := by
  simp only [opDemo38, Stmt.RealFree, storeBlk38_realFree, denseOp38M_realFree, Bool.and_true]
  rfl

set_option maxHeartbeats 16000000 in

public theorem opDemo38_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (opDemo38 n t g) m fun k m' ↦
      (∀ j < 6, Holds m' (opR038 n 4 + j) ([0, 8, 8, 0, 9, 0].getD j 0)) ∧
      (∀ j < 8, Holds m' (opO38 n 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) 8 ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g (keyBits38 n)) m' (denseOp38 reqD38 PState.empty).st
        cD cC) ∧
      Good (calls38 reqD38 A1 B1) (denseOp38 reqD38 PState.empty).st ∧
      (∀ r < 4, Holds m' (nsV38 n t g + r) 0) ∧
      k ≤ 220 + opCost38 (keyBits38 n) 2 4 5 6 20 24 24 25 := by
  have hb := (nsHyp38_sat hn).1
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, p11, p7, -, p6⟩ := nsPow38 z
  have hinv : (nsDictS38 n t g (keyBits38 n)).inv + 2 * (nsDictS38 n t g (keyBits38 n)).capI ≤
      nsBase38 n t g + stride38 n := by simp only [nsDictS38, e2, es]; omega
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨s37, s38, s39, sw, s256⟩ := seg38_facts n
  have l6 := ell38 hn
  obtain ⟨d1, d2, d3, d4, dA, dB, dO, dD, hok⟩ := demo_op38
  have hz6 : 64 ≤ zz38 n ^ 6 := le_trans z (Nat.le_self_pow (by norm_num) _)
  have hz16 : 64 ≤ zz38 n ^ 16 := le_trans z (Nat.le_self_pow (by norm_num) _)
  have eW : wsBase38 n = 38 * seg n := s38
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  have lw : opWords38.tail.length = 33 := rfl
  have bw : ∀ u ∈ opWords38.tail, u ≤ 3 := by decide
  unfold opDemo38
  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro c0 m0 ⟨R0, -, -, rfl⟩
  refine MemSpec.bind (storeBlk38_spec' [0, 0, 0] _ _ m0
    (by simp only [eV, List.length_cons, List.length_nil]; omega) (by omega)
    (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)) ?_
  rintro k1 m1 ⟨H1, O1, K1⟩
  refine MemSpec.bind (storeBlk38_spec' opWords38.tail _ _ m1 (by rw [lw]; omega) (by omega)
    (fun u hu ↦ by have := bw u hu; omega)) ?_
  rintro k2 m2 ⟨H2, O2, K2⟩
  rw [lw] at H2 O2 K2
  simp only [List.length_cons, List.length_nil] at H1 O1 K1
  have rep2 : DictRep38 (nsDictS38 n t g (keyBits38 n)) m2 PState.empty 1 1 :=
    dictRep38_congrNs ok R0 fun a fa ho ↦ by
      have hi := hinv
      simp only [OwnedNs38, nsDictS38] at ho hi
      refine (O2 a fa ?_).trans (O1 a fa ?_) <;> simp only [eV] <;> omega
  have vZ : ∀ r < 2 ^ reqD38.H, Holds m2 (nsV38 n t g + r) 0 := fun r hr ↦ by
    have hr4 : r < 4 := lt_of_lt_of_le hr (by decide)
    have := (O2 _ (by simp only [eV]; omega) (by simp only [eV]; omega)).trans (H1 r (by omega))
    interval_cases r <;> exact this
  have hL : ∀ i < opWords38.length, Holds m2 (wsBase38 n + i) (opWords38.getD i 0) :=
    fun i hi ↦ H2 i hi
  have eA := evArr_words (off := 0) (ev := reqD38.evA) hL (by decide) (by decide)
  rw [Nat.add_zero] at eA
  have mem : OpMem38 m2 n t g reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨eA, evArr_words (ev := reqD38.evB) hL (by decide) (by decide),
      ordArr_words (cs := reqD38.ordA) hL (by decide) (by decide),
      ordArr_words (cs := reqD38.ordB) hL (by decide) (by decide),
      ordArr_words (cs := reqD38.ordU) hL (by decide) (by decide), vZ⟩
  have hEA : ∀ e ∈ reqD38.evA, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have hEB : ∀ e ∈ reqD38.evB, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have inp : OpIn38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨by omega, by rw [s39, show reqD38.evA.length = 5 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.evB.length = 6 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      by unfold EvLt; decide, by unfold EvLt; decide,
      fun e he ↦ ⟨lt_of_lt_of_le (hEA e he).1 (by decide), by have := (hEA e he).2; omega⟩,
      fun e he ↦ ⟨lt_of_lt_of_le (hEB e he).1 (by decide), by have := (hEB e he).2; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H = 34 from rfl]; omega⟩
  refine MemSpec.mono (denseOp38M_spec (q := reqD38) (A := A1) (B := B1)
    (P := calls38 reqD38 A1 B1) (st := PState.empty) (Q := 0) hn ht hg hb
    (by show 2 ≤ _; omega) inp hok (fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩)
    (PState.empty_good _) mem rep2 (nsBudget38_init _)
    (by have : zz38 n ^ 3 ≤ zz38 n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        rw [dA, dB, dO]; omega)) ?_
  rintro k m' ⟨cD', cC', h1, h2, h3, h4, h5, -, h7, -, h9⟩
  rw [d1, d2] at h1
  rw [d3, d4] at h2 h3
  rw [dA, dB, dO, dD] at h9
  have e9 : opCost38 (keyBits38 n) reqD38.H reqD38.N reqD38.evA.length reqD38.evB.length 20 24 24
      25 = opCost38 (keyBits38 n) 2 4 5 6 20 24 24 25 := rfl
  refine ⟨h1, h2, h3, ⟨cD', cC', h4⟩, h5, fun r hr ↦ h7 r (lt_of_lt_of_le hr (by decide)), ?_⟩
  omega

public theorem opDemo38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (opDemo38 n t g) m :=
  SafeAtG.of_realFree_memSpec (opDemo38_realFree n t g) (opDemo38_spec hn ht hg m)

end BeyondImp038OpMachine

#print axioms BeyondImp038OpMachine.outRows38_flat
#print axioms BeyondImp038OpMachine.adjChg38_len
#print axioms BeyondImp038OpMachine.orRun38_append
#print axioms BeyondImp038OpMachine.orRun38_length
#print axioms BeyondImp038OpMachine.clr38_realFree
#print axioms BeyondImp038OpMachine.clr38_spec
#print axioms BeyondImp038OpMachine.opNum38
#print axioms BeyondImp038OpMachine.nsHead38_in
#print axioms BeyondImp038OpMachine.nsWrW38_in
#print axioms BeyondImp038OpMachine.nsSOrRec38_spec
#print axioms BeyondImp038OpMachine.orLoop38_realFree
#print axioms BeyondImp038OpMachine.orLoop38_spec
#print axioms BeyondImp038OpMachine.srcSt38_realFree
#print axioms BeyondImp038OpMachine.srcSt38_spec
#print axioms BeyondImp038OpMachine.denseOp38M_realFree
#print axioms BeyondImp038OpMachine.denseOp38M_spec
#print axioms BeyondImp038OpMachine.denseOp38M_safe
#print axioms BeyondImp038OpMachine.opCost38_le
#print axioms BeyondImp038OpMachine.adjChg38_flat_len
#print axioms BeyondImp038OpMachine.denseOp38M_sem
#print axioms BeyondImp038OpMachine.nsSDictRep38_otherH
#print axioms BeyondImp038OpMachine.reqOK38_canon
#print axioms BeyondImp038OpMachine.demo_op38
#print axioms BeyondImp038OpMachine.opDemo38_realFree
#print axioms BeyondImp038OpMachine.opDemo38_spec
#print axioms BeyondImp038OpMachine.opDemo38_safe
