module

public import BeyondImp038OpMachineAudit
public import BeyondImp037ConvMathAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038TaggedDesc
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
  BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038SrcMachine BeyondImp038DescMachine
  BeyondImp038OpMachine

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

theorem pairD_succ' (d : List DEnt) (H a : ℕ) (l : List ℕ) (i : ℕ) :
    pairD d H (a :: l) (i + 1) = pairD d H l i := by
  simp [pairD]

theorem rowsUpTo_cons' (d : List DEnt) (H a : ℕ) (l : List ℕ) : ∀ i,
    rowsUpTo d H (a :: l) (i + 1) = (pairD d H (a :: l) 0).1 ++ rowsUpTo d H l i
  | 0 => by simp [rowsUpTo]
  | i + 1 => by
    rw [rowsUpTo, rowsUpTo_cons' d H a l i, pairD_succ', rowsUpTo, List.append_assoc]

theorem rowsUpTo_mono' (d : List DEnt) (H : ℕ) (ids : List ℕ) {i : ℕ} :
    ∀ {j : ℕ}, i ≤ j → (rowsUpTo d H ids i).length ≤ (rowsUpTo d H ids j).length
  | 0, h => by obtain rfl : i = 0 := by omega
               exact le_rfl
  | j + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · rw [rowsUpTo, List.length_append]
      have := rowsUpTo_mono' d H ids (i := i) (j := j) (by omega)
      omega

theorem visUpTo_mono' (d : List DEnt) (H : ℕ) (ids : List ℕ) {i : ℕ} :
    ∀ {j : ℕ}, i ≤ j → visUpTo d H ids i ≤ visUpTo d H ids j
  | 0, h => by obtain rfl : i = 0 := by omega
               exact le_rfl
  | j + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · rw [visUpTo]
      have := visUpTo_mono' d H ids (i := i) (j := j) (by omega)
      omega

public theorem outRows38_length (d : List DEnt) (H : ℕ) : ∀ ids : List ℕ,
    (outRows38 d H ids).1.length = ids.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := outRows38_length d H (b :: rest)
    have r1 : (outRows38 d H (a :: b :: rest)).1 =
        (desc d H 0 a b).1 :: (outRows38 d H (b :: rest)).1 := rfl
    rw [r1, List.length_cons, ih]
    simp

public theorem outRows38_take (d : List DEnt) (H : ℕ) : ∀ (ids : List ℕ) (i : ℕ),
    i + 1 ≤ ids.length → ((outRows38 d H ids).1.take i).flatten = rowsUpTo d H ids i
  | _, 0, _ => by simp [rowsUpTo]
  | [], _ + 1, h => by simp at h
  | [_], _ + 1, h => by simp at h
  | a :: b :: rest, i + 1, h => by
    have ih := outRows38_take d H (b :: rest) i (by simp only [List.length_cons] at h ⊢; omega)
    have r1 : (outRows38 d H (a :: b :: rest)).1 =
        (desc d H 0 a b).1 :: (outRows38 d H (b :: rest)).1 := rfl
    rw [r1, List.take_succ_cons, List.flatten_cons, ih, rowsUpTo_cons']
    simp [pairD]

@[expose] public def allBodyT38 (L : DictLayout38) (W S O H off : ℕ) : Stmt :=
  .seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5))
  (.seq (derefWordCell (W + 12) 0 (W + 6))
  (.seq (derefWordCell (W + 12) 1 (W + 7))
  (.seq (desc38 L W S O)
  (.seq (storeWordDeref (W + 2) (W + 12) off)
  (.seq (addConstCell (W + 12) (W + 12) 1) (subConstCell (W + 11) (W + 11) 1)))))))

@[expose] public def descAllTagged38 (L : DictLayout38) (W S O R0 H B : ℕ) : Stmt :=
  .seq (copyWordCell (W + 2) B)
  (.seq (storeConstCell R0 (W + 12)) (whileCell (W + 11) (allBodyT38 L W S O H (B + 1 - R0))))

public theorem descAllTagged38_realFree (L : DictLayout38) (W S O R0 H B : ℕ) :
    (descAllTagged38 L W S O R0 H B).RealFree = true := rfl

public structure TagLay38 (w : ℕ) (L : DictLayout38) (W S H O cap R0 np B : ℕ) : Prop where
  a : AllLay38 w L W S H O cap R0 (np + 1)
  bo : O + cap ≤ B
  bw : B + np + 1 ≤ W

@[expose] public def TagWr38 (L : DictLayout38) (W S H O o0 n B np i : ℕ) : Prop :=
  AllWr L W S H O o0 n i ∨ (B ≤ i ∧ i < B + np + 1)

@[expose] public def TagInv {w : ℕ} (L : DictLayout38) (W S H O o0 R0 np n B : ℕ) (ids : List ℕ)
    (m₀ : Mem w) (st : PState) (cD cC : ℕ) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ np ∧ DictRep38 L m st cD cC ∧ Holds m (W + 11) (np - i) ∧ Holds m (W + 12) (R0 + i) ∧
    Holds m (W + 2) (o0 + (rowsUpTo st.dict H ids i).length) ∧
    OutRep m (O + o0) (rowsUpTo st.dict H ids i) ∧
    (∀ j, j ≤ i → Holds m (B + j) (o0 + (rowsUpTo st.dict H ids j).length)) ∧
    Only (TagWr38 L W S H O o0 n B np) m₀ m

section Tagged
variable {w : ℕ} {L : DictLayout38} {W S H O cap R0 : ℕ}

set_option maxHeartbeats 8000000 in

public theorem descAllTagged38_spec {ids : List ℕ} {np o0 B : ℕ}
    (lay : TagLay38 w L W S H O cap R0 np B) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (hlen : ids.length = np + 1)
    (hid : ∀ a ∈ ids, RepOK st.dict H 0 a)
    (har : ∀ i (hi : i < ids.length), Holds m (R0 + i) ids[i])
    (room : o0 + (descRows st.dict H ids).length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c11 : Holds m (W + 11) np) :
    MemSpec (descAllTagged38 L W S O R0 H B) m fun c m' ↦
      (∀ j (hj : j < (descRows st.dict H ids).length),
        Holds m' (O + o0 + j) (descRows st.dict H ids)[j]) ∧
      (∀ j, j < o0 → m' (BitVec.ofNat w (O + j)) = m (BitVec.ofNat w (O + j))) ∧
      Holds m' (W + 2) (o0 + (descRows st.dict H ids).length) ∧
      DictRep38 L m' st cD cC ∧
      Holds m' B o0 ∧
      (∀ j < np, Holds m' (B + j + 1)
        (o0 + ((outRows38 st.dict H ids).1.take (j + 1)).flatten.length)) ∧
      Only (TagWr38 L W S H O o0 (descRows st.dict H ids).length B np) m m' ∧
      c ≤ 225 * descAll st.dict H ids + 100 * np + 10 := by
  obtain ⟨eR, eV⟩ := rowsUpTo_all st.dict H ids
  rw [hlen, Nat.add_sub_cancel] at eR eV
  rw [← eR] at room
  rw [← eR, ← eV]
  set n := (rowsUpTo st.dict H ids np).length with hn
  have dl := lay.a.d
  have okk := dl.ok
  have lay0 := lay
  obtain ⟨⟨⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws0, sk, hb⟩, ws, ar⟩, bo, bw⟩ := lay0
  have hH : H < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b)
    have := pow_fit okk
    omega
  have gid : ∀ i, i ≤ np → RepOK st.dict H 0 (ids.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hid _ (List.getElem_mem _)
  have gar : ∀ i, i ≤ np → Holds m (R0 + i) (ids.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact har i (by omega)
  unfold descAllTagged38
  mstep copyWordCell_spec (v := BitVec.ofNat w o0) c2
  mstep storeConstCell_spec (k := R0)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (TagInv L W S H O o0 R0 np n B ids m st cD cC) (fun i ↦ np - i)
    (fun i ↦ 225 * (visUpTo st.dict H ids np - visUpTo st.dict H ids i) + 100 * (np - i))
    (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, rep.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [], by hread,
      by hread, by simp only [rowsUpTo, List.length_nil, Nat.add_zero]; hread,
      fun j hj ↦ by simp [rowsUpTo] at hj,
      fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simp only [rowsUpTo, List.length_nil, Nat.add_zero]; hread,
      fun i fi hi ↦ by unfold TagWr38 AllWr DescWr at hi; hrd []⟩) ?_
  · rintro i m' ⟨-, -, h11, -⟩
    exact ⟨_, h11⟩
  · rintro i m1 v ⟨hi, R1, h11, h12, h2, hO, hB, o⟩ hv hz
    have hlt : i < np := by
      by_contra hc
      rw [show np - i = 0 by omega] at h11
      rw [h11] at hv
      exact hz (by simpa using (Value.word.inj (Option.some.inj hv)).symm)
    obtain ⟨xa, ha⟩ := gid i (by omega)
    obtain ⟨xb, hb'⟩ := gid (i + 1) (by omega)
    have na : ¬ TagWr38 L W S H O o0 n B np (R0 + i) := by unfold TagWr38 AllWr DescWr; omega
    have nb : ¬ TagWr38 L W S H O o0 n B np (R0 + i + 1) := by unfold TagWr38 AllWr DescWr; omega
    have ai : Holds m1 (R0 + i) (ids.getD i 0) :=
      (o _ (by omega) na).trans (by have := gar i (by omega); hread)
    have bi : Holds m1 (R0 + i + 1) (ids.getD (i + 1) 0) :=
      (o _ (by omega) nb).trans (by have := gar (i + 1) (by omega); hread)
    have rmono := rowsUpTo_mono' st.dict H ids (i := i + 1) (j := np) (by omega)
    have vmono := visUpTo_mono' st.dict H ids (i := i + 1) (j := np) (by omega)
    simp only [rowsUpTo, pairD, List.length_append] at rmono
    simp only [visUpTo, pairD] at vmono
    unfold allBodyT38
    mstep storeConstCell_spec (k := H)
    mstep storeConstCell_spec (k := 0)
    mstep derefWordCell_spec (v := BitVec.ofNat w (ids.getD i 0)) (p := R0 + i) (by hread)
      (by hread)
    mstep derefWordCell_spec (v := BitVec.ofNat w (ids.getD (i + 1) 0)) (p := R0 + i) (by hread)
      (by hread)
    refine MemSpec.bind (desc38_spec (o0 := o0 + (rowsUpTo st.dict H ids i).length) dl
      (R1.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd []) wf le_rfl ha hb'
      (by omega) (by hread) (by hread) (by hread) (by hread)
      (by hread)) ?_
    rintro c1 m2 ⟨nw, old, len2, R2, O2, hc1⟩
    have s11 : m2 (BitVec.ofNat w (W + 11)) = _ := O2 _ (by omega) (by unfold DescWr; omega)
    have s12 : m2 (BitVec.ofNat w (W + 12)) = _ := O2 _ (by omega) (by unfold DescWr; omega)
    mstep storeWordDeref_spec (p := R0 + i) (off := B + 1 - R0) len2 (by rw [s12]; hread)
    rw [show R0 + i + (B + 1 - R0) = B + (i + 1) by omega]
    mstep addConstCell_spec (a := R0 + i) (by hrd [s12])
    mlast subConstCell_spec (a := np - i) (by hrd [s11])
    refine ⟨i + 1, ⟨by omega, R2.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [],
      ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [show np - (i + 1) = np - i - 1 by omega]; hread
    · hread
    · simp only [rowsUpTo, List.length_append]
      have := len2
      simp only [pairD]
      rw [← Nat.add_assoc o0]
      hread
    · intro j hj
      simp only [rowsUpTo, List.length_append] at hj
      by_cases hj' : j < (rowsUpTo st.dict H ids i).length
      · have h1 := hO j hj'
        have h2 := old (o0 + j) (by omega)
        simp only [rowsUpTo, List.getElem_append_left hj']
        rw [← Nat.add_assoc] at h2
        hrd [h2]
      · simp only [pairD] at hj
        have hj2 : j - (rowsUpTo st.dict H ids i).length <
            (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).1.length := by
          omega
        have h1 := nw _ hj2
        rw [show O + (o0 + (rowsUpTo st.dict H ids i).length) +
            (j - (rowsUpTo st.dict H ids i).length) = O + o0 + j by omega] at h1
        simp only [rowsUpTo, pairD, List.getElem_append_right (Nat.le_of_not_lt hj')]
        hread
    · intro j hj
      rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
      · have h1 := hB j (by omega)
        have h2 := O2 (B + j) (by omega) (by unfold DescWr; omega)
        hrd [h2]
      · rw [show j = i + 1 by omega]
        have e : o0 + (rowsUpTo st.dict H ids (i + 1)).length =
            o0 + (rowsUpTo st.dict H ids i).length +
              (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).1.length := by
          simp only [rowsUpTo, pairD, List.length_append]; omega
        rw [e]
        hread
    · refine o.trans (Only.trans (m₂ := m2) ?_ ?_)
      · refine Only.trans ?_ (O2.mono fun j hj ↦ Or.inl (Or.inl ?_))
        · intro j fj hj
          unfold TagWr38 AllWr DescWr at hj
          hrd []
        · unfold DescWr at hj ⊢
          omega
      · intro j fj hj
        unfold TagWr38 AllWr DescWr at hj
        hrd []
    · simp only [visUpTo, pairD]
      have : 225 * (visUpTo st.dict H ids np - visUpTo st.dict H ids i) =
          225 * (visUpTo st.dict H ids np - (visUpTo st.dict H ids i +
            (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).2)) +
          225 * (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).2 := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  · rintro c m' ⟨i, ⟨hi, R', h11, h12, h2, hO, hB, o⟩, hz, hc⟩
    have ei : i = np := by
      by_contra hc'
      rw [h11] at hz
      exact ofNat_word_ne_zero (by omega : 0 < np - i) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ei
    refine ⟨fun j hj ↦ hO j hj, fun j hj ↦ ?_, h2, R', ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · exact (o _ (by omega) (by unfold TagWr38 AllWr DescWr; omega)).trans (by hrd [])
    · simpa [rowsUpTo] using hB 0 (by omega)
    · rw [outRows38_take st.dict H ids (j + 1) (by omega)]
      exact hB (j + 1) (by omega)
    · refine Only.trans ?_ o
      intro j fj hj
      unfold TagWr38 AllWr DescWr at hj
      hrd []
    · have : visUpTo st.dict H ids 0 = 0 := rfl
      omega

public theorem descAllTagged38_safe (U : Catalogue w) {ids : List ℕ} {np o0 B : ℕ}
    (lay : TagLay38 w L W S H O cap R0 np B) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (hlen : ids.length = np + 1) (hid : ∀ a ∈ ids, RepOK st.dict H 0 a)
    (har : ∀ i (hi : i < ids.length), Holds m (R0 + i) ids[i])
    (room : o0 + (descRows st.dict H ids).length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c11 : Holds m (W + 11) np) :
    SafeAtG U (descAllTagged38 L W S O R0 H B) m :=
  SafeAtG.of_realFree_memSpec (descAllTagged38_realFree L W S O R0 H B)
    (descAllTagged38_spec lay rep wf hlen hid har room c2 c11)

end Tagged

theorem look38_memT {ids : List (ℕ × ℕ)} {Pr : ℕ → ℕ → Prop} (h : ∀ x ∈ ids, Pr x.1 x.2)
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

theorem good_of_dictT {P : List Call} {s t : PState} (g : Good P s) (wf : WF t.dict t.fresh)
    (hsub : s.dict ⊆ t.dict) (hc : t.cache = s.cache) : Good P t where
  wf := wf
  nd := hc ▸ g.nd
  disc := by
    rw [hc]
    intro c hcm
    obtain ⟨q, hq, h1, h2, h3⟩ := g.disc c hcm
    exact ⟨q, hq, rep_mono hsub h1, rep_mono hsub h2, rep_mono hsub h3⟩

theorem pre_zeroT (ev : List (ℕ × ℕ)) : pre ev 0 = fun _ ↦ false := by
  funext i; simp [pre]

theorem forall₂_leftT {α β : Type} {R : α → β → Prop} {Pr : α → Prop}
    (h : ∀ a b, R a b → Pr a) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, Pr a
  | _, _, .nil => by simp
  | _, _, .cons hr hf => by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h _ _ hr
    · exact forall₂_leftT h hf a ha

theorem ids_getDT {outs : List ℕ} {N i : ℕ} (hl : outs.length = N) (hi : i < N + 2) :
    (0 :: (outs ++ [0])).getD i 0 = if i = 0 ∨ i = N + 1 then 0 else outs.getD (i - 1) 0 := by
  rcases i with _ | i
  · simp
  · simp only [List.getD_cons_succ, Nat.add_sub_cancel]
    by_cases h : i = N
    · subst h; rw [List.getD_append_right _ _ _ _ (by omega), hl]; simp
    · rw [List.getD_append _ _ _ _ (by omega)]; simp [h]

local macro "hreadO" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

@[expose] public def opB38 (n N H : ℕ) : ℕ := opO38 n N + (N + 1) * 2 ^ H

@[expose] public def denseOpT38M (n t g b H N EA nA EB nB OA OB OU : ℕ) : Stmt :=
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
    (descAllTagged38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (opO38 n N) (opR038 n N) H
      (opB38 n N H)))))))))))

public theorem denseOpT38M_realFree (n t g b H N EA nA EB nB OA OB OU : ℕ) :
    (denseOpT38M n t g b H N EA nA EB nB OA OB OU).RealFree = true := rfl

public structure OpInT38 (n : ℕ) (q : DenseReq38) (EA EB OA OB OU : ℕ) : Prop where
  base : OpIn38 n q EA EB OA OB OU
  fitT : 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H + (q.N + 2) ≤ stride38 n

section Op
variable {n t g b : ℕ}

set_option maxHeartbeats 40000000 in

public theorem denseOpT38M_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpInT38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    MemSpec (denseOpT38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦ ∃ cD' cC',
      (∀ j < q.N + 2, Holds m' (opR038 n q.N + j) ((0 :: ((denseOp38 q st).outs ++ [0])).getD j 0)) ∧
      (∀ j < (denseOp38 q st).rows.flatten.length,
        Holds m' (opO38 n q.N + j) ((denseOp38 q st).rows.flatten.getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) (denseOp38 q st).rows.flatten.length ∧
      Holds m' (opB38 n q.N q.H) 0 ∧
      (∀ j < q.N + 1, Holds m' (opB38 n q.N q.H + j + 1)
        (((denseOp38 q st).rows.take (j + 1)).flatten.length)) ∧
      DictRep38 (nsDictS38 n t g b) m' (denseOp38 q st).st cD' cC' ∧
      Good P (denseOp38 q st).st ∧
      NsBudget38 b (Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB +
        (denseOp38 q st).workOr)) cD' cC' (denseOp38 q st).st ∧
      (∀ r < 2 ^ q.H, Holds m' (nsV38 n t g + r) 0) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 := by
  obtain ⟨⟨⟨wa1, wa2⟩, ⟨wb1, wb2⟩, ⟨oa1, oa2⟩, ⟨ob1, ob2⟩, ⟨ou1, ou2⟩, sAs, sBs, rAs, rBs, fit⟩,
    fitT⟩ := inp
  obtain ⟨arA, arB, orA, orB, orU, vZ⟩ := mem
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have lA : q.ordA.length = q.N := by simpa using hok.permA.length_eq
  have lB : q.ordB.length = q.N := by simpa using hok.permB.length_eq
  have memA : ∀ c ∈ q.ordU, c ∈ q.ordA := fun c hc ↦ hok.permA.mem_iff.2 (hok.permU.mem_iff.1 hc)
  have memB : ∀ c ∈ q.ordU, c ∈ q.ordB := fun c hc ↦ hok.permB.mem_iff.2 (hok.permU.mem_iff.1 hc)

  have ha0 : ∀ ev : List (ℕ × ℕ), ∀ s : PState, Rep s.dict q.H 0 0 (blk (pre ev 0) q.H 0) :=
    fun ev s ↦ by rw [pre_zeroT, blk_false]; exact rep_zero _ _ _
  obtain ⟨wA, xA, cA, fA, rA, -⟩ := srcIds38_spec q.H q.evA A q.ordA 0 0 st good.wf (ha0 _ _)
    (fun j hj i hi ↦ by rw [Nat.zero_add]; exact hok.evA j hj i hi)
  set sA := srcIds38 q.H q.evA 0 q.ordA 0 st with hsA
  obtain ⟨wB, xB, cB, fB, rB, -⟩ := srcIds38_spec q.H q.evB B q.ordB 0 0 sA.2.1 wA (ha0 _ _)
    (fun j hj i hi ↦ by rw [Nat.zero_add]; exact hok.evB j hj i hi)
  set sB := srcIds38 q.H q.evB 0 q.ordB 0 sA.2.1 with hsB
  have gB : Good P sB.2.1 := good_of_dictT good wB (xA.trans xB).dict.subset (cB.trans cA)
  have hreq : ∀ c ∈ q.ordU, c < q.N ∧ (⟨A c, B c⟩ : Call) ∈ P ∧
      Rep sB.2.1.dict q.H 0 (look38 sA.1 c) (blk (A c) q.H 0) ∧
      Rep sB.2.1.dict q.H 0 (look38 sB.1 c) (blk (B c) q.H 0) := fun c hc ↦
    ⟨List.mem_range.1 (hok.permU.subset hc), hP c hc,
      look38_memT (Pr := fun c a ↦ Rep sB.2.1.dict q.H 0 a (blk (A c) q.H 0))
        (fun x hx ↦ rep_mono xB.dict.subset (rA x hx)) (by rw [fA]; exact memA c hc),
      look38_memT (Pr := fun c a ↦ Rep sB.2.1.dict q.H 0 a (blk (B c) q.H 0)) rB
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
  rw [es] at fit fitT
  have inC : ∀ x, nsBase38 n t g ≤ x → x < nsR38 n t g b + 12 → InNs38 n t g x :=
    fun x h1 h2 ↦ nsHead38_in hn h1 (by omega)
  have outNs : ∀ x, x < nsBase38 n t g → ¬ InNs38 n t g x := fun x hx h ↦ by unfold InNs38 at h; omega
  have outNs' : ∀ x, wsBase38 n ≤ x → ¬ InNs38 n t g x := fun x hx h ↦ by
    unfold InNs38 at h; rw [es] at h; omega
  have inH : ∀ x, hd ≤ x → x < hd + zz38 n ^ 16 → InHeader38 n x := fun x h1 h2 ↦ by
    unfold InHeader38; rw [es]; exact ⟨h1, h2⟩
  unfold denseOpT38M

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
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun i hi ↦ ?_) (by hreadO) (by hreadO) (by hreadO)) ?_
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    simp (disch := omega) only [cellUpdate_other]
  · have hcN := (hreq c hc).1
    have := (t2 _ (by omega) (by omega)).trans (a1 c (memA c hc))
    hreadO
  · have hcN := (hreq c hc).1
    have := b2 c (memB c hc)
    hreadO
  · have := (t2 _ (by omega) (by omega)).trans ((t1 _ (by omega) (by omega)).trans (orU i hi))
    hreadO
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
    rw [hids, ids_getDT lO hi]
    split_ifs with h0
    · rcases h0 with rfl | rfl
      · have h := f3 (opR038 n q.N) (by omega) (nOr _ (by omega) (by omega))
        have : Holds m3 (opR038 n q.N) 0 := h.trans (by hreadO)
        rw [Nat.add_zero]; hreadO
      · have h := f3 (opR038 n q.N + q.N + 1) (by omega) (nOr _ (by omega) (by omega))
        have : Holds m3 (opR038 n q.N + q.N + 1) 0 := h.trans (by hreadO)
        rw [show opR038 n q.N + (q.N + 1) = opR038 n q.N + q.N + 1 by ring]; hreadO
    · have := o3 (i - 1) (by omega)
      rw [show opR038 n q.N + i = opR038 n q.N + 1 + (i - 1) by omega]
      hreadO

  have lay : AllLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H
      (opO38 n q.N) ((q.N + 1) * 2 ^ q.H) (opR038 n q.N) (q.N + 1 + 1) :=
    ⟨⟨ok, by omega, by simp only [nsS38, eW]; omega, by simp only [nsS38, nsDictS38]; omega,
      n6⟩, by simp only [nsS38, eW]; omega, by omega⟩
  have hid : ∀ a ∈ ids, RepOK o.2.1.dict q.H 0 a := by
    intro a ha
    rw [hids, List.mem_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with rfl | ha | rfl
    · exact ⟨_, rep_zero _ _ _⟩
    · exact forall₂_leftT (fun u c h ↦ ⟨_, h.1⟩) hout a ha
    · exact ⟨_, rep_zero _ _ _⟩
  have hlen : ids.length = q.N + 1 + 1 := by simp [hids, lO]
  have eB : opB38 n q.N q.H = hd + 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H := rfl
  have tlay : TagLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H
      (opO38 n q.N) ((q.N + 1) * 2 ^ q.H) (opR038 n q.N) (q.N + 1) (opB38 n q.N q.H) :=
    ⟨lay, by omega, by rw [eB, eW]; omega⟩
  refine MemSpec.mono (descAllTagged38_spec (o0 := 0) tlay
    (dictRep38_congrNs ok rep3 fun a fa ho ↦ ?_) gF.wf hlen hid
    (fun i hi ↦ by rw [← List.getD_eq_getElem _ 0]; exact hR0 i (by omega))
    (by rw [← eR]; omega) (by hreadO) (by hreadO)) ?_
  · simp only [OwnedNs38, nsDictS38, ei] at ho
    simp (disch := omega) only [cellUpdate_other]
  rintro k4 m4 ⟨d1, -, d3, d4, dB0, dBs, d5, d6⟩
  rw [← eR, ← eV] at *
  have nAll : ∀ x, x < opO38 n q.N → x < nsBase38 n t g →
      ¬ TagWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H (opO38 n q.N) 0
        dd.1.flatten.length (opB38 n q.N q.H) (q.N + 1) x := fun x h1 h2 h ↦ by
    simp only [TagWr38, AllWr, DescWr, nsS38, nsDictS38, eW, eB] at h; omega
  have nAllV : ∀ r < 2 ^ q.H, ¬ TagWr38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) q.H
      (opO38 n q.N) 0 dd.1.flatten.length (opB38 n q.N q.H) (q.N + 1) (nsV38 n t g + r) :=
    fun r hr h ↦ by
      simp only [TagWr38, AllWr, DescWr, nsS38, nsDictS38, eW, eV0, eB] at h; omega
  refine ⟨cD3, cC3, fun j hj ↦ ?_, fun j hj ↦ ?_, by simpa using d3, dB0, fun j hj ↦ ?_, d4, gF,
    ?_, fun r hr ↦ ?_, ?_, ?_⟩
  · exact (d5 _ (by omega) (nAll _ (by omega) (by omega))).trans (hR0 j hj)
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using d1 j hj
  · simpa [hdd] using dBs j hj
  · rw [show Q + 3 * (sA.2.2 + sB.2.2 + o.2.2) = Q + 3 * sA.2.2 + 3 * sB.2.2 + 3 * o.2.2 by ring]
    exact bud3
  · refine (d5 _ (by simp only [eV0]; omega) (nAllV r hr)).trans ?_
    have := (f3 _ (by simp only [eV0]; omega) fun h ↦ by
      rcases h with h | h | h
      · simp only [Wr38, nsDictS38, eW] at h; omega
      · omega
      · omega).trans (show Holds _ (nsV38 n t g + r) 0 by have := v2 r hr; hreadO)
    hreadO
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
    · simp only [TagWr38, AllWr, DescWr, nsS38, nsDictS38, eW, eB] at h
      rcases h with (((h | h | h | h) | h) | h)
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inr (inH _ (by omega) (by omega))
      · exact Or.inl (nsHead38_in hn (by omega) (by omega))
      · exact Or.inr (inH _ (by omega) (by omega))
  · unfold opCost38
    have e1 := Nat.mul_add (1044 * b + 900) sA.2.2 sB.2.2
    have e2 := Nat.mul_add q.H q.evA.length q.evB.length
    omega

end Op

public theorem denseOpT38M_safe {n t g b : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38}
    (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ} (inp : OpInT38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    SafeAtG U (denseOpT38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m :=
  SafeAtG.of_realFree_memSpec (denseOpT38M_realFree _ _ _ _ _ _ _ _ _ _ _ _ _)
    (denseOpT38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ)

@[expose] public def taggedChanges38 (rows : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range rows.length).flatMap fun j => (rows.getD j []).map fun i => (i, j)

@[expose] public def offs38 (rows : List (List ℕ)) : List ℕ :=
  (List.range (rows.length + 1)).map fun j => (rows.take j).flatten.length

@[expose] public def regroup38 (flat B : List ℕ) : List (List ℕ) :=
  (List.range (B.length - 1)).map fun j =>
    (flat.drop (B.getD j 0)).take (B.getD (j + 1) 0 - B.getD j 0)

@[expose] public def tagOf38 (flat B : List ℕ) : List (ℕ × ℕ) := taggedChanges38 (regroup38 flat B)

theorem seg38 (rows : List (List ℕ)) (j : ℕ) (hj : j < rows.length) :
    (rows.take (j + 1)).flatten.length = (rows.take j).flatten.length + rows[j].length ∧
    (rows.flatten.drop (rows.take j).flatten.length).take rows[j].length = rows[j] := by
  have e1 : rows.take (j + 1) = rows.take j ++ [rows[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have e2 : rows.flatten = (rows.take j).flatten ++ (rows[j] ++ (rows.drop (j + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop j rows]
    rw [List.flatten_append, List.drop_eq_getElem_cons hj, List.flatten_cons]
  refine ⟨by rw [e1, List.flatten_append, List.length_append]; simp, ?_⟩
  rw [e2, List.drop_left, List.take_left]

public theorem offs38_length (rows : List (List ℕ)) : (offs38 rows).length = rows.length + 1 := by
  simp [offs38]

public theorem offs38_getD (rows : List (List ℕ)) {j : ℕ} (hj : j ≤ rows.length) :
    (offs38 rows).getD j 0 = (rows.take j).flatten.length := by
  rw [List.getD_eq_getElem _ _ (by rw [offs38_length]; omega)]
  simp [offs38]

public theorem rows_getD_eq38 (rows : List (List ℕ)) {j : ℕ} (hj : j < rows.length) :
    rows.getD j [] = (rows.flatten.drop ((offs38 rows).getD j 0)).take
      ((offs38 rows).getD (j + 1) 0 - (offs38 rows).getD j 0) := by
  rw [offs38_getD rows (by omega), offs38_getD rows (by omega), List.getD_eq_getElem _ _ hj]
  obtain ⟨a, b⟩ := seg38 rows j hj
  rw [a, Nat.add_sub_cancel_left, b]

public theorem regroup38_offs (rows : List (List ℕ)) : regroup38 rows.flatten (offs38 rows) = rows := by
  apply List.ext_getElem
  · simp [regroup38, offs38_length]
  · intro j h1 h2
    simp only [regroup38, List.getElem_map, List.getElem_range]
    rw [← rows_getD_eq38 rows h2, List.getD_eq_getElem _ _ h2]

public theorem tagOf38_offs (rows : List (List ℕ)) :
    tagOf38 rows.flatten (offs38 rows) = taggedChanges38 rows := by
  rw [tagOf38, regroup38_offs]

public theorem cex_rows38 :
    adjChg38 0 (zcol :: ([fun _ ↦ true, zcol] ++ [zcol])) = [[0], [0], []] ∧
    adjChg38 0 (zcol :: ([zcol, fun _ ↦ true] ++ [zcol])) = [[], [0], [0]] := by
  refine ⟨?_, ?_⟩ <;> decide

public theorem cex_tagged38 :
    ([[0], [0], []] : List (List ℕ)).flatten = [0, 0] ∧
    ([[], [0], [0]] : List (List ℕ)).flatten = [0, 0] ∧
    taggedChanges38 [[0], [0], []] = [(0, 0), (0, 1)] ∧
    taggedChanges38 [[], [0], [0]] = [(0, 1), (0, 2)] ∧
    offs38 [[0], [0], []] = [0, 1, 2, 2] ∧ offs38 [[], [0], [0]] = [0, 0, 1, 2] ∧
    tagOf38 [0, 0] [0, 1, 2, 2] = [(0, 0), (0, 1)] ∧
    tagOf38 [0, 0] [0, 0, 1, 2] = [(0, 1), (0, 2)] := by
  decide

public theorem no_flat_decoder38 :
    ¬ ∃ f : List ℕ → List (ℕ × ℕ), ∀ rows, f rows.flatten = taggedChanges38 rows := by
  rintro ⟨f, hf⟩
  have h1 := hf [[0], [0], []]
  have h2 := hf [[], [0], [0]]
  obtain ⟨e1, e2, t1, t2, -⟩ := cex_tagged38
  rw [e1, t1] at h1
  rw [e2, t2] at h2
  rw [h1] at h2
  exact absurd h2 (by decide)

public theorem adjChg38_length (H : ℕ) : ∀ cols : List (ℕ → Bool),
    (adjChg38 H cols).length = cols.length - 1
  | [] => rfl
  | [_] => rfl
  | v :: w :: rest => by
    have ih := adjChg38_length H (w :: rest)
    have e : adjChg38 H (v :: w :: rest) = chgRows H v w :: adjChg38 H (w :: rest) := rfl
    rw [e, List.length_cons, ih]
    simp

theorem adjChg38_getD (H : ℕ) : ∀ (cols : List (ℕ → Bool)) (j : ℕ), j + 1 < cols.length →
    (adjChg38 H cols).getD j [] = chgRows H (cols.getD j zcol) (cols.getD (j + 1) zcol)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | v :: w :: rest, 0, _ => rfl
  | v :: w :: rest, j + 1, h => by
    have ih := adjChg38_getD H (w :: rest) j (by simp only [List.length_cons] at h ⊢; omega)
    have e : adjChg38 H (v :: w :: rest) = chgRows H v w :: adjChg38 H (w :: rest) := rfl
    rw [e, List.getD_cons_succ, ih]
    simp only [List.getD_cons_succ]

theorem ext_col38 {R : ℕ → List (ℕ × ℕ)} {H : ℕ} {μ : List ℕ} {cols : List (ℕ → Bool)}
    (hl : cols.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ H,
      cols.getD j zcol i = BeyondImp037ConvMath.bit R i (μ.getD j 0))
    (j i : ℕ) (hi : i < 2 ^ H) :
    (zcol :: (cols ++ [zcol])).getD j zcol i =
      BeyondImp037ConvMath.cbit R i (BeyondImp037ConvMath.tcol μ j) := by
  rcases j with _ | k
  · simp [BeyondImp037ConvMath.tcol, BeyondImp037ConvMath.cbit, zcol]
  · rw [List.getD_cons_succ]
    by_cases hk : k < μ.length
    · rw [List.getD_append _ _ _ _ (by omega), hc k hk i hi]
      simp [BeyondImp037ConvMath.tcol, BeyondImp037ConvMath.cbit, List.getElem?_eq_getElem hk]
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      have : ([zcol] : List (ℕ → Bool)).getD (k - cols.length) zcol = zcol := by
        rcases Nat.lt_or_ge (k - cols.length) 1 with h | h
        · obtain e : k - cols.length = 0 := by omega
          rw [e]; rfl
        · rw [List.getD_eq_default _ _ (by simpa using h)]
      rw [this]
      simp [BeyondImp037ConvMath.tcol, BeyondImp037ConvMath.cbit, zcol,
        List.getElem?_eq_none (by omega : μ.length ≤ k)]

public theorem taggedChanges38_targetEvents {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H : ℕ} {μ : List ℕ} {cols : List (ℕ → Bool)} (hl : cols.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ H,
      cols.getD j zcol i = BeyondImp037ConvMath.bit R i (μ.getD j 0)) :
    taggedChanges38 (adjChg38 H (zcol :: (cols ++ [zcol]))) =
      BeyondImp037ConvMath.targetEvents R H μ := by
  have hlen : (adjChg38 H (zcol :: (cols ++ [zcol]))).length = μ.length + 1 := by
    rw [adjChg38_length]; simp [hl]
  unfold taggedChanges38 BeyondImp037ConvMath.targetEvents
  rw [hlen]
  refine List.flatMap_congr fun j hj ↦ ?_
  rw [List.mem_range] at hj
  rw [adjChg38_getD H _ j (by simp only [List.length_cons, List.length_append, List.length_nil]; omega),
    BeyondImp037ConvMath.descend_root hR]
  congr 1
  unfold chgRows
  rw [← List.range_eq_range']
  refine List.filter_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [ext_col38 hl hc j i hi, ext_col38 hl hc (j + 1) i hi]

public theorem denseOp38_targetEvents {q : DenseReq38} {A B : ℕ → ℕ → Bool} {P : List Call}
    {st : PState} (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    (good : Good P st) {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = BeyondImp037ConvMath.bit R i (μ.getD j 0)) :
    taggedChanges38 (denseOp38 q st).rows = BeyondImp037ConvMath.targetEvents R q.H μ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrows, -⟩ := denseOp38_spec q A B st hok hP good
  rw [hrows]
  refine taggedChanges38_targetEvents hR (by simp [ucols38, hl]) fun j hj i hi ↦ ?_
  rw [← hc j hj i hi]
  have hj' : j < q.ordU.length := by omega
  simp only [ucols38, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
    Option.map_some, Option.getD_some]

public theorem denseOpT38M_offs {n t g b : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpInT38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    MemSpec (denseOpT38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun _ m' ↦
      (∀ j < (denseOp38 q st).rows.flatten.length,
        Holds m' (opO38 n q.N + j) ((denseOp38 q st).rows.flatten.getD j 0)) ∧
      (offs38 (denseOp38 q st).rows).length = q.N + 2 ∧
      (∀ j < q.N + 2, Holds m' (opB38 n q.N q.H + j) ((offs38 (denseOp38 q st).rows).getD j 0)) ∧
      tagOf38 (denseOp38 q st).rows.flatten (offs38 (denseOp38 q st).rows) =
        taggedChanges38 (denseOp38 q st).rows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrows, -⟩ := denseOp38_spec q A B st hok hP good
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have hl : (denseOp38 q st).rows.length = q.N + 1 := by
    rw [hrows, adjChg38_length]; simp [ucols38, lU]
  refine MemSpec.mono (denseOpT38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ) ?_
  rintro k m' ⟨cD', cC', -, h2, -, hB0, hBs, -⟩
  refine ⟨h2, by rw [offs38_length, hl], fun j hj ↦ ?_, tagOf38_offs _⟩
  rw [offs38_getD _ (by omega)]
  rcases j with _ | j
  · simpa using hB0
  · rw [← Nat.add_assoc]; exact hBs j (by omega)

theorem storeBlkT' {w : ℕ} (vs : List ℕ) : ∀ (base v : ℕ) (m : Mem w),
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
    hreadO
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
        hreadO
      · have := h1 i (by simpa using hi)
        rw [show base + 1 + i = base + (i + 1) by omega] at this
        simpa using this
    · refine (Only.upd (Only.refl _ _) (P := fun x ↦ base ≤ x ∧ x < base + (us.length + 1) + 1)
        (by omega) (by omega)).trans (h2.mono fun x hx ↦ by omega)
    · simp only [List.length_cons]; omega

theorem evArr_wordsT {w : ℕ} {m : Mem w} {base off : ℕ} {L : List ℕ} {ev : List (ℕ × ℕ)}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + 2 * ev.length ≤ L.length)
    (he : ∀ t < ev.length, L.getD (off + 2 * t) 0 = (ev.getD t (0, 0)).1 ∧
      L.getD (off + 2 * t + 1) 0 = (ev.getD t (0, 0)).2) :
    EvArr m (base + off) ev := fun t ht ↦ by
  obtain ⟨e1, e2⟩ := he t ht
  refine ⟨?_, ?_⟩
  · rw [← e1, show base + off + 2 * t = base + (off + 2 * t) by ring]; exact hL _ (by omega)
  · rw [← e2, show base + off + 2 * t + 1 = base + (off + 2 * t + 1) by ring]; exact hL _ (by omega)

theorem ordArr_wordsT {w : ℕ} {m : Mem w} {base off : ℕ} {L cs : List ℕ}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + cs.length ≤ L.length)
    (he : ∀ k < cs.length, L.getD (off + k) 0 = cs.getD k 0) : OrdArr m (base + off) cs :=
  fun k hk ↦ by rw [← he k hk, Nat.add_assoc]; exact hL _ (by omega)

public theorem demoT_rows38 :
    r1.rows = [[0, 1], [], [0, 1], [0, 2], [0, 2]] ∧ offs38 r1.rows = [0, 2, 2, 4, 6, 8] ∧
    taggedChanges38 r1.rows =
      [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
    tagOf38 [0, 1, 0, 1, 0, 2, 0, 2] [0, 2, 2, 4, 6, 8] = taggedChanges38 r1.rows := by
  refine ⟨by decide, by decide, by decide, by decide⟩

@[expose] public def opDemoT38 (n t g : ℕ) : Stmt :=
  .seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeBlk38 (nsV38 n t g) 0 [0, 0, 0])
  (.seq (storeBlk38 (wsBase38 n) 0 opWords38.tail)
    (denseOpT38M n t g (keyBits38 n) 2 4 (wsBase38 n) 5 (wsBase38 n + 10) 6 (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30))))

public theorem opDemoT38_realFree (n t g : ℕ) : (opDemoT38 n t g).RealFree = true := by
  simp only [opDemoT38, Stmt.RealFree, storeBlk38_realFree, denseOpT38M_realFree, Bool.and_true]
  rfl

set_option maxHeartbeats 16000000 in

public theorem opDemoT38_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (opDemoT38 n t g) m fun k m' ↦
      (∀ j < 6, Holds m' (opR038 n 4 + j) ([0, 8, 8, 0, 9, 0].getD j 0)) ∧
      (∀ j < 8, Holds m' (opO38 n 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) 8 ∧
      (∀ j < 6, Holds m' (opB38 n 4 2 + j) ([0, 2, 2, 4, 6, 8].getD j 0)) ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g (keyBits38 n)) m' (denseOp38 reqD38 PState.empty).st
        cD cC) ∧
      Good (calls38 reqD38 A1 B1) (denseOp38 reqD38 PState.empty).st ∧
      (∀ r < 4, Holds m' (nsV38 n t g + r) 0) ∧
      k ≤ 220 + opCost38 (keyBits38 n) 2 4 5 6 20 24 24 25 + 4 := by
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
  unfold opDemoT38
  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro c0 m0 ⟨R0, -, -, rfl⟩
  refine MemSpec.bind (storeBlkT' [0, 0, 0] _ _ m0
    (by simp only [eV, List.length_cons, List.length_nil]; omega) (by omega)
    (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega)) ?_
  rintro k1 m1 ⟨H1, O1, K1⟩
  refine MemSpec.bind (storeBlkT' opWords38.tail _ _ m1 (by rw [lw]; omega) (by omega)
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
  have eA := evArr_wordsT (off := 0) (ev := reqD38.evA) hL (by decide) (by decide)
  rw [Nat.add_zero] at eA
  have mem : OpMem38 m2 n t g reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨eA, evArr_wordsT (ev := reqD38.evB) hL (by decide) (by decide),
      ordArr_wordsT (cs := reqD38.ordA) hL (by decide) (by decide),
      ordArr_wordsT (cs := reqD38.ordB) hL (by decide) (by decide),
      ordArr_wordsT (cs := reqD38.ordU) hL (by decide) (by decide), vZ⟩
  have hEA : ∀ e ∈ reqD38.evA, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have hEB : ∀ e ∈ reqD38.evB, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have inp : OpInT38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨⟨by omega, by rw [s39, show reqD38.evA.length = 5 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.evB.length = 6 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      by unfold EvLt; decide, by unfold EvLt; decide,
      fun e he ↦ ⟨lt_of_lt_of_le (hEA e he).1 (by decide), by have := (hEA e he).2; omega⟩,
      fun e he ↦ ⟨lt_of_lt_of_le (hEB e he).1 (by decide), by have := (hEB e he).2; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H = 34 from rfl]; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H + (reqD38.N + 2) = 40
        from rfl]; omega⟩
  refine MemSpec.mono (denseOpT38M_spec (q := reqD38) (A := A1) (B := B1)
    (P := calls38 reqD38 A1 B1) (st := PState.empty) (Q := 0) hn ht hg hb
    (by show 2 ≤ _; omega) inp hok (fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩)
    (PState.empty_good _) mem rep2 (nsBudget38_init _)
    (by have : zz38 n ^ 3 ≤ zz38 n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        rw [dA, dB, dO]; omega)) ?_
  rintro k m' ⟨cD', cC', h1, h2, h3, hB0, hBs, h4, h5, -, h7, -, h9⟩
  rw [d1, d2] at h1
  rw [d3, d4] at h2 h3
  rw [d3] at hBs
  rw [dA, dB, dO, dD] at h9
  have e9 : opCost38 (keyBits38 n) reqD38.H reqD38.N reqD38.evA.length reqD38.evB.length 20 24 24
      25 = opCost38 (keyBits38 n) 2 4 5 6 20 24 24 25 := rfl
  have offs : ∀ j < 5, (r1.rows.take (j + 1)).flatten.length = [0, 2, 2, 4, 6, 8].getD (j + 1) 0 := by
    decide
  refine ⟨h1, h2, h3, fun j hj ↦ ?_, ⟨cD', cC', h4⟩, h5,
    fun r hr ↦ h7 r (lt_of_lt_of_le hr (by decide)), ?_⟩
  · rcases j with _ | j
    · exact hB0
    · rw [← offs j (by omega), ← Nat.add_assoc]
      exact hBs j (by show j < 4 + 1; omega)
  · omega

public theorem opDemoT38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (opDemoT38 n t g) m :=
  SafeAtG.of_realFree_memSpec (opDemoT38_realFree n t g) (opDemoT38_spec hn ht hg m)

end BeyondImp038TaggedDesc

#print axioms BeyondImp038TaggedDesc.outRows38_length
#print axioms BeyondImp038TaggedDesc.outRows38_take
#print axioms BeyondImp038TaggedDesc.descAllTagged38_realFree
#print axioms BeyondImp038TaggedDesc.descAllTagged38_spec
#print axioms BeyondImp038TaggedDesc.descAllTagged38_safe
#print axioms BeyondImp038TaggedDesc.denseOpT38M_realFree
#print axioms BeyondImp038TaggedDesc.denseOpT38M_spec
#print axioms BeyondImp038TaggedDesc.denseOpT38M_safe
#print axioms BeyondImp038TaggedDesc.offs38_length
#print axioms BeyondImp038TaggedDesc.offs38_getD
#print axioms BeyondImp038TaggedDesc.rows_getD_eq38
#print axioms BeyondImp038TaggedDesc.regroup38_offs
#print axioms BeyondImp038TaggedDesc.tagOf38_offs
#print axioms BeyondImp038TaggedDesc.cex_rows38
#print axioms BeyondImp038TaggedDesc.cex_tagged38
#print axioms BeyondImp038TaggedDesc.no_flat_decoder38
#print axioms BeyondImp038TaggedDesc.adjChg38_length
#print axioms BeyondImp038TaggedDesc.taggedChanges38_targetEvents
#print axioms BeyondImp038TaggedDesc.denseOp38_targetEvents
#print axioms BeyondImp038TaggedDesc.denseOpT38M_offs
#print axioms BeyondImp038TaggedDesc.demoT_rows38
#print axioms BeyondImp038TaggedDesc.opDemoT38_realFree
#print axioms BeyondImp038TaggedDesc.opDemoT38_spec
#print axioms BeyondImp038TaggedDesc.opDemoT38_safe
