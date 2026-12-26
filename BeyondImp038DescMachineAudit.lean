module

public import BeyondImp038OrMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DescMachine
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
open BeyondImp038OrMachine

public structure Tsk where
  h : ℕ
  k : ℕ
  a : ℕ
  b : ℕ

public structure WCfg where
  stk : List Tsk
  out : List ℕ

@[expose] public def wstep (d : List DEnt) : WCfg → WCfg
  | ⟨[], out⟩ => ⟨[], out⟩
  | ⟨t :: rest, out⟩ =>
    if t.a = t.b then ⟨rest, out⟩
    else if t.h = 0 then ⟨rest, out ++ [t.k]⟩
    else ⟨⟨t.h - 1, 2 * t.k, (kids d t.h t.k t.a).1, (kids d t.h t.k t.b).1⟩ ::
      ⟨t.h - 1, 2 * t.k + 1, (kids d t.h t.k t.a).2, (kids d t.h t.k t.b).2⟩ :: rest, out⟩

public theorem wstep_nil (d : List DEnt) (out : List ℕ) : wstep d ⟨[], out⟩ = ⟨[], out⟩ := rfl

public theorem wstep_run (d : List DEnt) (h : ℕ) : ∀ (k a b : ℕ) (rest : List Tsk) (out : List ℕ),
    (wstep d)^[(desc d h k a b).2] ⟨⟨h, k, a, b⟩ :: rest, out⟩ =
      ⟨rest, out ++ (desc d h k a b).1⟩ := by
  induction h with
  | zero =>
    intro k a b rest out
    by_cases hab : a = b
    · subst hab; simp [desc, wstep]
    · simp [desc, hab, wstep]
  | succ h ih =>
    intro k a b rest out
    by_cases hab : a = b
    · subst hab; simp [desc, wstep]
    · set A := kids d (h + 1) k a with hA
      set B := kids d (h + 1) k b with hB
      have e1 := ih (2 * k) A.1 B.1 (⟨h, 2 * k + 1, A.2, B.2⟩ :: rest) out
      have e2 := ih (2 * k + 1) A.2 B.2 rest (out ++ (desc d h (2 * k) A.1 B.1).1)
      have eD : desc d (h + 1) k a b = ((desc d h (2 * k) A.1 B.1).1 ++
          (desc d h (2 * k + 1) A.2 B.2).1,
          1 + (desc d h (2 * k) A.1 B.1).2 + (desc d h (2 * k + 1) A.2 B.2).2) := by
        simp only [desc, hab, ite_false]; rfl
      have s1 : wstep d ⟨⟨h + 1, k, a, b⟩ :: rest, out⟩ =
          ⟨⟨h, 2 * k, A.1, B.1⟩ :: ⟨h, 2 * k + 1, A.2, B.2⟩ :: rest, out⟩ := by
        simp [wstep, hab, hA, hB]
      rw [eD]
      simp only
      rw [show 1 + (desc d h (2 * k) A.1 B.1).2 + (desc d h (2 * k + 1) A.2 B.2).2 =
          (desc d h (2 * k + 1) A.2 B.2).2 + ((desc d h (2 * k) A.1 B.1).2 + 1) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, s1, e1, e2,
        List.append_assoc]

public theorem desc_rows (d : List DEnt) (h : ℕ) : ∀ (k a b : ℕ), ∀ j ∈ (desc d h k a b).1,
    k * 2 ^ h ≤ j ∧ j < (k + 1) * 2 ^ h := by
  induction h with
  | zero =>
    intro k a b j hj
    by_cases hab : a = b
    · subst hab; simp [desc] at hj
    · simp [desc, hab] at hj; subst hj; simp
  | succ h ih =>
    intro k a b j hj
    by_cases hab : a = b
    · subst hab; simp [desc] at hj
    · simp only [desc, hab, ite_false, List.mem_append] at hj
      rcases hj with hj | hj
      · obtain ⟨h1, h2⟩ := ih _ _ _ j hj
        constructor
        · calc k * 2 ^ (h + 1) = 2 * k * 2 ^ h := by ring
            _ ≤ j := h1
        · calc j < (2 * k + 1) * 2 ^ h := h2
            _ ≤ (k + 1) * 2 ^ (h + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := h)]
      · obtain ⟨h1, h2⟩ := ih _ _ _ j hj
        constructor
        · calc k * 2 ^ (h + 1) ≤ (2 * k + 1) * 2 ^ h := by rw [pow_succ]; nlinarith
            _ ≤ j := h1
        · calc j < (2 * k + 1 + 1) * 2 ^ h := h2
            _ = (k + 1) * 2 ^ (h + 1) := by ring

public theorem desc_rows_lt {d : List DEnt} {H h k a b : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h)) :
    ∀ j ∈ (desc d h k a b).1, j < 2 ^ H := by
  intro j hj
  have := (desc_rows d h k a b j hj).2
  have e : 2 ^ H = 2 ^ (H - h) * 2 ^ h := by rw [← pow_add]; congr 1; omega
  have : (k + 1) * 2 ^ h ≤ 2 ^ (H - h) * 2 ^ h := Nat.mul_le_mul_right _ hn.2
  omega

@[expose] public def Dep (H : ℕ) : List Tsk → Prop
  | [] => True
  | t :: rest => t.h + rest.length ≤ H ∧ Dep H rest

public structure TOK (d : List DEnt) (t : Tsk) : Prop where
  a : RepOK d t.h t.k t.a
  b : RepOK d t.h t.k t.b

public structure COK (H : ℕ) (d : List DEnt) (g : WCfg) : Prop where
  tasks : ∀ t ∈ g.stk, TOK d t
  dep : Dep H g.stk

public theorem dep_wstep {H : ℕ} (d : List DEnt) {g : WCfg} (h : Dep H g.stk) :
    Dep H (wstep d g).stk := by
  obtain ⟨stk, out⟩ := g
  cases stk with
  | nil => exact h
  | cons t rest =>
    obtain ⟨h1, h2⟩ := h
    simp only [wstep]
    split_ifs with e1 e2
    · exact h2
    · exact h2
    · refine ⟨?_, ?_, h2⟩ <;> dsimp only <;> (try simp only [List.length_cons]) <;> omega

public theorem dep_length {H : ℕ} {stk : List Tsk} (h : Dep H stk) : stk.length ≤ H + 1 := by
  cases stk with
  | nil => simp
  | cons t rest => have := h.1; simp only [List.length_cons]; omega

public theorem desc_depth (d : List DEnt) (h k a b : ℕ) (out : List ℕ) (n : ℕ) :
    ((wstep d)^[n] ⟨[⟨h, k, a, b⟩], out⟩).stk.length ≤ h + 1 := by
  suffices ∀ n (g : WCfg), Dep h g.stk → Dep h ((wstep d)^[n] g).stk from
    dep_length (this n _ ⟨by simp, trivial⟩)
  intro n
  induction n with
  | zero => intro g hg; exact hg
  | succ n ih => intro g hg; rw [Function.iterate_succ_apply]; exact ih _ (dep_wstep d hg)

theorem repOK_kids' {d : List DEnt} {fr : ℕ} (wf : WF d fr) {h k a : ℕ}
    (hr : RepOK d (h + 1) k a) :
    RepOK d h (2 * k) (kids d (h + 1) k a).1 ∧ RepOK d h (2 * k + 1) (kids d (h + 1) k a).2 := by
  obtain ⟨z, hz⟩ := hr
  have hl := rep_length hz
  have e : z = z.take (2 ^ h) ++ z.drop (2 ^ h) := (List.take_append_drop _ _).symm
  rw [e] at hz
  have hx : (z.take (2 ^ h)).length = 2 ^ h := by
    rw [List.length_take, hl, pow_succ]; omega
  obtain ⟨h1, h2⟩ := rep_split wf hz hx
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

public theorem cok_wstep {H : ℕ} {d : List DEnt} {fr : ℕ} (wf : WF d fr) {g : WCfg}
    (ok : COK H d g) : COK H d (wstep d g) := by
  refine ⟨?_, dep_wstep d ok.dep⟩
  obtain ⟨stk, out⟩ := g
  cases stk with
  | nil => exact ok.tasks
  | cons t rest =>
    have tk := ok.tasks t (List.mem_cons_self ..)
    have tr : ∀ u ∈ rest, TOK d u := fun u hu ↦ ok.tasks u (List.mem_cons_of_mem _ hu)
    obtain ⟨h, k, a, b⟩ := t
    by_cases hab : a = b
    · simpa [wstep, hab] using tr
    by_cases h0 : h = 0
    · simpa [wstep, hab, h0] using tr
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨ka1, ka2⟩ := repOK_kids' wf tk.a
    obtain ⟨kb1, kb2⟩ := repOK_kids' wf tk.b
    intro u hu
    simp only [wstep, hab, ite_false, Nat.add_one_ne_zero, Nat.add_sub_cancel,
      List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact ⟨ka1, kb1⟩
    · exact ⟨ka2, kb2⟩
    · exact tr u hu

public theorem cok_depth {H : ℕ} {d : List DEnt} {g : WCfg} (ok : COK H d g) :
    g.stk.length ≤ H + 1 := dep_length ok.dep

public theorem wstep_out (d : List DEnt) (g : WCfg) : g.out.length ≤ (wstep d g).out.length := by
  obtain ⟨stk, out⟩ := g
  cases stk with
  | nil => exact le_rfl
  | cons t rest =>
    simp only [wstep]
    split_ifs <;> simp

public theorem iterate_out (d : List DEnt) : ∀ (n : ℕ) (g : WCfg),
    g.out.length ≤ ((wstep d)^[n] g).out.length
  | 0, _ => le_rfl
  | n + 1, g => by
    rw [Function.iterate_succ_apply]
    exact (wstep_out d g).trans (iterate_out d n _)

public theorem cellUpdate_eq' {w a b : ℕ} (m : Mem w) (v : Value w) (h : a = b) :
    cellUpdate m b v (BitVec.ofNat w a) = some v := by
  subst h; exact cellUpdate_same m a v

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

public structure DescLay38 (w : ℕ) (L : DictLayout38) (W S H O cap : ℕ) : Prop where
  ok : L.OK w
  out : O + cap ≤ W
  ws : W + 11 ≤ S
  sk : S + 4 * (H + 1) ≤ L.X
  hb : H ≤ L.b

public structure TaskRep {w : ℕ} (m : Mem w) (p : ℕ) (t : Tsk) : Prop where
  h : Holds m p t.h
  k : Holds m (p + 1) t.k
  a : Holds m (p + 2) t.a
  b : Holds m (p + 3) t.b

@[expose] public def StkRepT {w : ℕ} (m : Mem w) (S : ℕ) : List Tsk → Prop
  | [] => True
  | t :: rest => TaskRep m (S + 4 * rest.length) t ∧ StkRepT m S rest

@[expose] public def OutRep {w : ℕ} (m : Mem w) (B : ℕ) (out : List ℕ) : Prop :=
  ∀ j (hj : j < out.length), Holds m (B + j) out[j]

public structure XRep {w : ℕ} (L : DictLayout38) (W S O o0 : ℕ) (m : Mem w) (st : PState)
    (cD cC : ℕ) (g : WCfg) : Prop where
  dict : DictRep38 L m st cD cC
  depth : Holds m W g.stk.length
  ptr : Holds m (W + 1) (S + 4 * g.stk.length)
  len : Holds m (W + 2) (o0 + g.out.length)
  out : OutRep m (O + o0) g.out
  stk : StkRepT m S g.stk

@[expose] public def DescWr (L : DictLayout38) (W S H O o0 n i : ℕ) : Prop :=
  (W ≤ i ∧ i < W + 11) ∨ (S ≤ i ∧ i < S + 4 * (H + 1)) ∨ (L.X + 3 ≤ i ∧ i < L.X + 7) ∨
    (O + o0 ≤ i ∧ i < O + o0 + n)

@[expose] public def StepWr (L : DictLayout38) (W S H O o0 T n i : ℕ) : Prop :=
  (W ≤ i ∧ i < W + 11) ∨ (T ≤ i ∧ i < S + 4 * (H + 1)) ∨ (L.X + 3 ≤ i ∧ i < L.X + 7) ∨
    (O + o0 ≤ i ∧ i < O + o0 + n)

public theorem stepWr_descWr {L : DictLayout38} {W S H O o0 T n i : ℕ} (hT : S ≤ T)
    (h : StepWr L W S H O o0 T n i) : DescWr L W S H O o0 n i := by
  unfold StepWr at h; unfold DescWr; omega

public theorem descWr_mono {L : DictLayout38} {W S H O o0 n n' i : ℕ} (hn : n ≤ n')
    (h : DescWr L W S H O o0 n i) : DescWr L W S H O o0 n' i := by
  unfold DescWr at h ⊢; omega

public theorem StkRepT.congr {w S : ℕ} {m₁ m₂ : Mem w} :
    ∀ {ts : List Tsk}, StkRepT m₁ S ts →
      (∀ i, i < 2 ^ w → S ≤ i → i < S + 4 * ts.length →
        m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i)) → S + 4 * ts.length ≤ 2 ^ w →
      StkRepT m₂ S ts
  | [], _, _, _ => trivial
  | t :: rest, ⟨ht, hr⟩, same, fit => by
    simp only [List.length_cons] at same fit
    refine ⟨⟨?_, ?_, ?_, ?_⟩, StkRepT.congr hr (fun i fi li ui ↦ same i fi li (by omega))
      (by omega)⟩
    · exact (same _ (by omega) (by omega) (by omega)).trans ht.h
    · exact (same _ (by omega) (by omega) (by omega)).trans ht.k
    · exact (same _ (by omega) (by omega) (by omega)).trans ht.a
    · exact (same _ (by omega) (by omega) (by omega)).trans ht.b

@[expose] public def popE (W : ℕ) : Stmt :=
  .seq (subConstCell (W + 1) (W + 1) 4)
  (.seq (subConstCell W W 1)
  (.seq (derefWordCell (W + 1) 0 (W + 4))
  (.seq (derefWordCell (W + 1) 1 (W + 5))
  (.seq (derefWordCell (W + 1) 2 (W + 6))
  (.seq (derefWordCell (W + 1) 3 (W + 7)) (wordOpCells .eq (W + 8) (W + 6) (W + 7)))))))

@[expose] public def leafE (W O : ℕ) : Stmt :=
  .seq (storeWordDeref (W + 5) (W + 2) O) (addConstCell (W + 2) (W + 2) 1)

@[expose] public def innerE (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (copyWordCell (W + 6) (L.X + 3))
  (.seq (kids38 L)
  (.seq (copyWordCell (L.X + 4) (W + 9))
  (.seq (copyWordCell (L.X + 5) (W + 10))
  (.seq (copyWordCell (W + 7) (L.X + 3))
  (.seq (kids38 L)
  (.seq (subConstCell (W + 4) (W + 4) 1)
  (.seq (wordOpCells .add (W + 5) (W + 5) (W + 5))
  (.seq (addConstCell (W + 8) (W + 5) 1)
  (.seq (storeWordDeref (W + 4) (W + 1) 0)
  (.seq (storeWordDeref (W + 8) (W + 1) 1)
  (.seq (storeWordDeref (W + 10) (W + 1) 2)
  (.seq (storeWordDeref (L.X + 5) (W + 1) 3)
  (.seq (storeWordDeref (W + 4) (W + 1) 4)
  (.seq (storeWordDeref (W + 5) (W + 1) 5)
  (.seq (storeWordDeref (W + 9) (W + 1) 6)
  (.seq (storeWordDeref (L.X + 4) (W + 1) 7)
  (.seq (addConstCell (W + 1) (W + 1) 8) (addConstCell W W 2))))))))))))))))))

@[expose] public def bodyE (W : ℕ) (L : DictLayout38) (O : ℕ) : Stmt :=
  .seq (popE W)
    (iteCell (W + 8) (iteCell (W + 4) (leafE W O) (innerE W L)) (storeConstCell 0 (W + 8)))

@[expose] public def desc38 (L : DictLayout38) (W S O : ℕ) : Stmt :=
  .seq (storeConstCell 0 W)
  (.seq (storeConstCell S (W + 1))
  (.seq (storeWordDeref (W + 4) (W + 1) 0)
  (.seq (storeWordDeref (W + 5) (W + 1) 1)
  (.seq (storeWordDeref (W + 6) (W + 1) 2)
  (.seq (storeWordDeref (W + 7) (W + 1) 3)
  (.seq (addConstCell (W + 1) (W + 1) 4)
  (.seq (addConstCell W W 1) (whileCell W (bodyE W L O)))))))))

theorem eval_eq_nat {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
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

theorem eval_dbl {w a : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w a)) =
      some (.word (BitVec.ofNat w (2 * a))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul]

section Pop
variable {w : ℕ} {m : Mem w}

public theorem popE_spec {W n p : ℕ} {t : Tsk} (fitW : W + 11 < 2 ^ w) (fit : p + 4 < 2 ^ w)
    (dis : W + 11 ≤ p) (dC : Holds m W (n + 1)) (pC : Holds m (W + 1) (p + 4))
    (T : TaskRep m p t) (ha : t.a < 2 ^ w) (hb : t.b < 2 ^ w) :
    MemSpec (popE W) m fun c m' ↦ c = 47 ∧ Holds m' W n ∧ Holds m' (W + 1) p ∧
      Holds m' (W + 4) t.h ∧ Holds m' (W + 5) t.k ∧ Holds m' (W + 6) t.a ∧
      Holds m' (W + 7) t.b ∧ Holds m' (W + 8) (if t.a = t.b then 1 else 0) ∧
      ∀ i, i < 2 ^ w → i ≠ W → i ≠ W + 1 → (i < W + 4 ∨ W + 9 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  obtain ⟨T0, T1, T2, T3⟩ := T
  unfold popE
  mstep subConstCell_spec pC
  mstep subConstCell_spec (a := n + 1) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w t.h) (p := p) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w t.k) (p := p) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w t.a) (p := p) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w t.b) (p := p) (by hread) (by hread)
  mlast wordOpCells_spec (by hread) (by hread) (eval_eq_nat ha hb)
  refine ⟨rfl, by hread, by hread, by hread, by hread, by hread, by hread, by hread, ?_⟩
  intro i fi n1 n2 n3
  simp (disch := omega) only [cellUpdate_other]

end Pop

public structure Popped {w : ℕ} (W S o0 : ℕ) (m m1 : Mem w) (n : ℕ) (out : List ℕ) (t : Tsk) :
    Prop where
  d : Holds m1 W n
  p : Holds m1 (W + 1) (S + 4 * n)
  l : Holds m1 (W + 2) (o0 + out.length)
  h : Holds m1 (W + 4) t.h
  k : Holds m1 (W + 5) t.k
  a : Holds m1 (W + 6) t.a
  b : Holds m1 (W + 7) t.b
  same : ∀ i, i < 2 ^ w → (i < W ∨ W + 11 ≤ i) → m1 (BitVec.ofNat w i) = m (BitVec.ofNat w i)

@[expose] public def EPost {w : ℕ} (L : DictLayout38) (W S H O o0 : ℕ) (m : Mem w) (st : PState)
    (cD cC : ℕ) (g : WCfg) (T B : ℕ) : ℕ → Mem w → Prop := fun c m' ↦
  XRep L W S O o0 m' st cD cC g ∧ Only (StepWr L W S H O o0 T g.out.length) m m' ∧ c ≤ B

section Cases
variable {w : ℕ} {L : DictLayout38} {W S H O cap : ℕ}

set_option maxHeartbeats 4000000 in

public theorem eqE_spec (lay : DescLay38 w L W S H O cap) {m m1 : Mem w} {st : PState}
    {cD cC o0 : ℕ} {t : Tsk} {rest : List Tsk} {out : List ℕ}
    (R : XRep L W S O o0 m st cD cC ⟨t :: rest, out⟩) (C : COK H st.dict ⟨t :: rest, out⟩)
    (P : Popped W S o0 m m1 rest.length out t) (hab : t.a = t.b)
    (room : o0 + (wstep st.dict ⟨t :: rest, out⟩).out.length ≤ cap) :
    MemSpec (storeConstCell 0 (W + 8)) m1
      (EPost L W S H O o0 m st cD cC (wstep st.dict ⟨t :: rest, out⟩) (S + 4 * rest.length) 3) := by
  have e : wstep st.dict ⟨t :: rest, out⟩ = ⟨rest, out⟩ := by simp [wstep, hab]
  rw [e] at room ⊢
  try simp only at room
  have okk := lay.ok
  have dep : t.h + rest.length ≤ H := C.dep.1
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb⟩ := lay
  obtain ⟨Pd, Pp, Pl, Ph, Pk, Pa, Pb, Ps⟩ := P
  have SR := R.stk.2
  mlast storeConstCell_spec
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by omega⟩
  · exact R.dict.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [Ps]
  · hread
  · hread
  · hread
  · intro j hj
    have := R.out j hj
    dsimp only at hj this
    hrd [Ps]
  · exact SR.congr (fun i fi li ui ↦ by hrd [Ps]) (by omega)
  · intro i fi hi
    unfold StepWr at hi
    hrd [Ps]

set_option maxHeartbeats 4000000 in

public theorem leafE_spec (lay : DescLay38 w L W S H O cap) {m m1 : Mem w} {st : PState}
    {cD cC o0 : ℕ} {t : Tsk} {rest : List Tsk} {out : List ℕ}
    (R : XRep L W S O o0 m st cD cC ⟨t :: rest, out⟩) (C : COK H st.dict ⟨t :: rest, out⟩)
    (P : Popped W S o0 m m1 rest.length out t) (hab : t.a ≠ t.b) (h0 : t.h = 0)
    (room : o0 + (wstep st.dict ⟨t :: rest, out⟩).out.length ≤ cap) :
    MemSpec (leafE W O) m1
      (EPost L W S H O o0 m st cD cC (wstep st.dict ⟨t :: rest, out⟩) (S + 4 * rest.length) 13) := by
  have e : wstep st.dict ⟨t :: rest, out⟩ = ⟨rest, out ++ [t.k]⟩ := by simp [wstep, hab, h0]
  rw [e] at room ⊢
  try simp only [List.length_append, List.length_singleton] at room
  have okk := lay.ok
  have dep : t.h + rest.length ≤ H := C.dep.1
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb⟩ := lay
  obtain ⟨Pd, Pp, Pl, Ph, Pk, Pa, Pb, Ps⟩ := P
  have SR := R.stk.2
  unfold leafE
  mstep storeWordDeref_spec Pk Pl
  mlast addConstCell_spec (by hread)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by omega⟩
  · exact R.dict.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [Ps]
  · hread
  · hread
  · simp only [List.length_append, List.length_singleton]
    hread
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hj' : j < out.length
    · rw [List.getElem_append_left hj']
      have := R.out j hj'
      dsimp only at this
      hrd [Ps]
    · obtain rfl : j = out.length := by omega
      have ek : (out ++ [t.k])[out.length]'(by simp) = t.k := by simp
      simp only [ek]
      hread
  · exact SR.congr (fun i fi li ui ↦ by hrd [Ps]) (by omega)
  · intro i fi hi
    unfold StepWr at hi
    simp only [List.length_append, List.length_singleton] at hi
    hrd [Ps]

set_option maxHeartbeats 16000000 in

public theorem innerE_spec (lay : DescLay38 w L W S H O cap) {m m1 : Mem w} {st : PState}
    {cD cC o0 : ℕ} (wf : WF st.dict st.fresh) {t : Tsk} {rest : List Tsk} {out : List ℕ}
    (R : XRep L W S O o0 m st cD cC ⟨t :: rest, out⟩) (C : COK H st.dict ⟨t :: rest, out⟩)
    (P : Popped W S o0 m m1 rest.length out t) (hab : t.a ≠ t.b) (h0 : t.h ≠ 0)
    (room : o0 + (wstep st.dict ⟨t :: rest, out⟩).out.length ≤ cap) :
    MemSpec (innerE W L) m1
      (EPost L W S H O o0 m st cD cC (wstep st.dict ⟨t :: rest, out⟩) (S + 4 * rest.length)
        163) := by
  have tk := C.tasks t (List.mem_cons_self ..)
  have dep : t.h + rest.length ≤ H := C.dep.1
  obtain ⟨Pd, Pp, Pl, Ph, Pk, Pa, Pb, Ps⟩ := P
  obtain ⟨h, k, a, b⟩ := t
  obtain ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩ := tk
  dsimp only at hab h0 dep Ph Pk Pa Pb hxa hxb
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have e : wstep st.dict ⟨⟨h' + 1, k, a, b⟩ :: rest, out⟩ =
      ⟨⟨h', 2 * k, (kids st.dict (h' + 1) k a).1, (kids st.dict (h' + 1) k b).1⟩ ::
        ⟨h', 2 * k + 1, (kids st.dict (h' + 1) k a).2, (kids st.dict (h' + 1) k b).2⟩ :: rest,
        out⟩ := by
    simp [wstep, hab]
  rw [e] at room ⊢
  dsimp only at room
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb⟩ := lay
  have SR := R.stk.2
  unfold innerE
  mstep copyWordCell_spec Pa
  refine MemSpec.bind (kids38_spec (h := h' + 1) (k := k) (a := a) okk
    (R.dict.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [Ps]) wf
    (kids_pre_of_rep hxa) (by hread)) ?_
  rintro c1 m3 ⟨ka1, ka2, R3, keep3, hc1⟩
  have k3 : ∀ i, i < 2 ^ w → (i < L.X + 4 ∨ L.X + 7 ≤ i) →
      m3 (BitVec.ofNat w i) =
        cellUpdate m1 (L.X + 3) (.word (BitVec.ofNat w a)) (BitVec.ofNat w i) :=
    fun i fi hi ↦ keep3 i fi (Nat.zero_le _) hi
  mstep copyWordCell_spec ka1
  mstep copyWordCell_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k a).2) (by hread)
  mstep copyWordCell_spec (v := BitVec.ofNat w b) (by hrd [k3])
  refine MemSpec.bind (kids38_spec (h := h' + 1) (k := k) (a := b) okk
    (R3.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd []) wf
    (kids_pre_of_rep hxb) (by hread)) ?_
  rintro c2 m7 ⟨kb1, kb2, R7, keep7, hc2⟩
  have k7 : ∀ i, i < 2 ^ w → (i < L.X + 4 ∨ L.X + 7 ≤ i) →
      m7 (BitVec.ofNat w i) =
        cellUpdate (cellUpdate (cellUpdate m3 (W + 9)
          (.word (BitVec.ofNat w (kids st.dict (h' + 1) k a).1))) (W + 10)
          (.word (BitVec.ofNat w (kids st.dict (h' + 1) k a).2))) (L.X + 3)
          (.word (BitVec.ofNat w b)) (BitVec.ofNat w i) :=
    fun i fi hi ↦ keep7 i fi (Nat.zero_le _) hi
  mstep subConstCell_spec (a := h' + 1) (by hrd [k7, k3])
  mstep wordOpCells_spec (a := BitVec.ofNat w k) (b := BitVec.ofNat w k) (by hrd [k7, k3])
    (by hrd [k7, k3]) eval_dbl
  mstep addConstCell_spec (a := 2 * k) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w (h' + 1 - 1)) (p := S + 4 * rest.length)
    (by hread) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (2 * k + 1)) (p := S + 4 * rest.length)
    (by hread) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k a).2)
    (p := S + 4 * rest.length) (by hrd [k7]) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k b).2)
    (p := S + 4 * rest.length) (by hread) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (h' + 1 - 1)) (p := S + 4 * rest.length)
    (by hread) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (2 * k)) (p := S + 4 * rest.length)
    (by hread) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k a).1)
    (p := S + 4 * rest.length) (by hrd [k7]) (by hrd [k7, k3])
  mstep storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k b).1)
    (p := S + 4 * rest.length) (by hread) (by hrd [k7, k3])
  mstep addConstCell_spec (a := S + 4 * rest.length) (by hrd [k7, k3])
  mlast addConstCell_spec (a := rest.length) (by hrd [k7, k3])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by omega⟩
  · exact R7.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd []
  · hread
  · simp only [List.length_cons]
    rw [show S + 4 * (rest.length + 1 + 1) = S + 4 * rest.length + 8 by ring]
    hread
  · hrd [k7, k3, Ps]
  · intro j hj
    have := R.out j hj
    dsimp only at hj this
    hrd [k7, k3, Ps]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try dsimp only) <;>
      (try simp only [List.length_cons])
    · hread
    · hread
    · hread
    · hread
    · hread
    · hread
    · hread
    · hread
    · exact SR.congr (fun i fi li ui ↦ by hrd [k7, k3, Ps]) (by omega)
  · intro i fi hi
    unfold StepWr at hi
    hrd [k7, k3, Ps]

end Cases

section Body
variable {w : ℕ} {L : DictLayout38} {W S H O cap : ℕ}

set_option maxHeartbeats 4000000 in

public theorem bodyE_spec (lay : DescLay38 w L W S H O cap) {m : Mem w} {st : PState}
    {cD cC o0 : ℕ} (wf : WF st.dict st.fresh) {g : WCfg} (R : XRep L W S O o0 m st cD cC g)
    (C : COK H st.dict g) (ne : g.stk ≠ []) (room : o0 + (wstep st.dict g).out.length ≤ cap) :
    MemSpec (bodyE W L O) m fun c m' ↦ XRep L W S O o0 m' st cD cC (wstep st.dict g) ∧
      (∃ T, S ≤ T ∧ Only (StepWr L W S H O o0 T (wstep st.dict g).out.length) m m') ∧
      c + 4 ≤ 225 := by
  obtain ⟨stk, out⟩ := g
  cases stk with
  | nil => exact absurd rfl ne
  | cons t rest =>
  have okk := lay.ok
  have lay' := lay
  have pf := pow_fit okk
  have bl : L.b < 2 ^ L.b := Nat.lt_two_pow_self
  have tk := C.tasks t (List.mem_cons_self ..)
  have ha := repOK_lt okk R.dict tk.a
  have hb' := repOK_lt okk R.dict tk.b
  have dep : t.h + rest.length ≤ H := C.dep.1
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb⟩ := lay
  have TR : TaskRep m (S + 4 * rest.length) t := R.stk.1
  have dC : Holds m W (rest.length + 1) := R.depth
  have pC : Holds m (W + 1) (S + 4 * rest.length + 4) := by
    have := R.ptr
    simp only [List.length_cons] at this
    rw [show S + 4 * rest.length + 4 = S + 4 * (rest.length + 1) by ring]
    exact this
  have lC : Holds m (W + 2) (o0 + out.length) := R.len
  unfold bodyE
  refine MemSpec.bind (popE_spec (n := rest.length) (p := S + 4 * rest.length) (by omega)
    (by omega) (by omega) dC pC TR (by omega) (by omega)) ?_
  rintro c1 m1 ⟨rfl, d1, p1, h1, k1, a1, b1, f1, s1⟩
  have P : Popped W S o0 m m1 rest.length out t :=
    ⟨d1, p1, (s1 (W + 2) (by omega) (by omega) (by omega) (by omega)).trans lC, h1, k1, a1, b1,
      fun i fi hi ↦ s1 i fi (by omega) (by omega) (by omega)⟩
  by_cases hab : t.a = t.b
  · simp only [hab, ↓reduceIte] at f1
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) f1
      (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    refine MemSpec.mono (eqE_spec lay' R C P hab room) ?_
    rintro c m' ⟨X', O', hc⟩
    exact ⟨X', ⟨_, by omega, O'⟩, by omega⟩
  · simp only [hab, ↓reduceIte] at f1
    refine MemSpec.iteCell_zero f1 ?_ (by omega)
    by_cases h0 : t.h = 0
    · refine MemSpec.iteCell_zero (by rw [h0] at h1; exact h1) ?_ (by omega)
      refine MemSpec.mono (leafE_spec lay' R C P hab h0 room) ?_
      rintro c m' ⟨X', O', hc⟩
      exact ⟨X', ⟨_, by omega, O'⟩, by omega⟩
    · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w t.h) h1
        (ofNat_word_ne_zero (Nat.pos_of_ne_zero h0) (by omega)) ?_ (by omega)
      refine MemSpec.mono (innerE_spec lay' wf R C P hab h0 room) ?_
      rintro c m' ⟨X', O', hc⟩
      exact ⟨X', ⟨_, by omega, O'⟩, by omega⟩

end Body

section Loop
variable {w : ℕ} {L : DictLayout38} {W S H O cap : ℕ}

theorem iterate_nil (d : List DEnt) (n : ℕ) (out : List ℕ) :
    (wstep d)^[n] ⟨[], out⟩ = ⟨[], out⟩ :=
  Function.iterate_fixed (wstep_nil d out) n

@[expose] public def LoopInvE {w : ℕ} (L : DictLayout38) (W S H O o0 : ℕ) (m₀ : Mem w)
    (st : PState) (cD cC : ℕ) (gfin : WCfg) (N : ℕ) (q : WCfg × ℕ) (m : Mem w) : Prop :=
  XRep L W S O o0 m st cD cC q.1 ∧ COK H st.dict q.1 ∧ (wstep st.dict)^[q.2] q.1 = gfin ∧
    q.2 ≤ N ∧ Only (DescWr L W S H O o0 gfin.out.length) m₀ m

set_option maxHeartbeats 1000000 in

public theorem loopE_spec (lay : DescLay38 w L W S H O cap) {m : Mem w} {st : PState}
    {cD cC o0 : ℕ} (wf : WF st.dict st.fresh) {g₀ gfin : WCfg} {N : ℕ}
    (R : XRep L W S O o0 m st cD cC g₀) (C : COK H st.dict g₀)
    (run : (wstep st.dict)^[N] g₀ = gfin) (fin : gfin.stk = [])
    (room : o0 + gfin.out.length ≤ cap) :
    MemSpec (whileCell W (bodyE W L O)) m fun c m' ↦ XRep L W S O o0 m' st cD cC gfin ∧
      Only (DescWr L W S H O o0 gfin.out.length) m m' ∧ c ≤ 225 * N + 3 := by
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb⟩ := lay
  have bH : H + 1 < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b)
    have := pow_fit okk
    omega
  refine MemSpec.mono (MemSpec.whileCell (G := WCfg × ℕ)
    (LoopInvE L W S H O o0 m st cD cC gfin N) (fun q ↦ q.2) (fun q ↦ 225 * q.2) (by omega) ?_ ?_
    (g := (g₀, N)) ⟨R, C, run, le_rfl, Only.refl _ _⟩) ?_
  · rintro q m' ⟨R', -⟩
    exact ⟨_, R'.depth⟩
  · rintro ⟨g, n⟩ m' v ⟨R', C', run', hn, o⟩ hv hz
    simp only at run' hn
    have ne : g.stk ≠ [] := by
      intro e
      have d := R'.depth
      rw [e] at d
      rw [d] at hv
      exact hz (by simpa using (Value.word.inj (Option.some.inj hv)).symm)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      refine ⟨n - 1, ?_⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp only [Function.iterate_zero, id] at run'; subst run'
        exact absurd fin ne
      · omega
    have run2 : (wstep st.dict)^[n'] (wstep st.dict g) = gfin := by
      rw [← Function.iterate_succ_apply]; exact run'
    have hle : (wstep st.dict g).out.length ≤ gfin.out.length := by
      rw [← run2]; exact iterate_out _ _ _
    refine MemSpec.mono (bodyE_spec lay' wf R' C' ne (by simp only; omega)) ?_
    rintro c m'' ⟨R'', ⟨T, hT, o'⟩, hc⟩
    refine ⟨(wstep st.dict g, n'), ⟨R'', cok_wstep wf C', run2, by omega, o.trans ?_⟩,
      by simp only; omega, by simp only; omega⟩
    exact o'.mono fun i hi ↦ descWr_mono hle (stepWr_descWr hT hi)
  · rintro c m' ⟨⟨g, n⟩, ⟨R', C', run', hn, o⟩, hz, hc⟩
    simp only at run' hn hc
    have ge : g = gfin := by
      obtain ⟨stk, out⟩ := g
      cases stk with
      | nil => rw [iterate_nil] at run'; exact run'
      | cons t rest =>
        exfalso
        have d := R'.depth
        have dl := cok_depth C'
        simp only [List.length_cons] at d dl
        rw [d] at hz
        exact ofNat_word_ne_zero (Nat.succ_pos _) (by omega) (Value.word.inj (Option.some.inj hz))
    subst ge
    have : 225 * n ≤ 225 * N := Nat.mul_le_mul_left _ hn
    exact ⟨R', o, by omega⟩

end Loop

section Main
variable {w : ℕ} {L : DictLayout38} {W S H O cap : ℕ}

set_option maxHeartbeats 2000000 in

public theorem desc38_spec (lay : DescLay38 w L W S H O cap) {m : Mem w} {st : PState}
    {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh) {h k a b o0 : ℕ}
    (hH : h ≤ H) {x y : List Bool} (ha : Rep st.dict h k a x) (hb : Rep st.dict h k b y)
    (room : o0 + (desc st.dict h k a b).1.length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k)
    (c6 : Holds m (W + 6) a) (c7 : Holds m (W + 7) b) :
    MemSpec (desc38 L W S O) m fun c m' ↦
      (∀ j (hj : j < (desc st.dict h k a b).1.length),
        Holds m' (O + o0 + j) (desc st.dict h k a b).1[j]) ∧
      (∀ j, j < o0 → m' (BitVec.ofNat w (O + j)) = m (BitVec.ofNat w (O + j))) ∧
      Holds m' (W + 2) (o0 + (desc st.dict h k a b).1.length) ∧
      DictRep38 L m' st cD cC ∧
      Only (DescWr L W S H O o0 (desc st.dict h k a b).1.length) m m' ∧
      c ≤ 225 * (desc st.dict h k a b).2 + 50 := by
  have run := wstep_run st.dict h k a b [] []
  simp only [List.nil_append] at run
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws, sk, hb'⟩ := lay
  have C1 : COK H st.dict ⟨[⟨h, k, a, b⟩], []⟩ :=
    ⟨fun t ht ↦ by
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨⟨x, ha⟩, ⟨y, hb⟩⟩, ⟨by simp only [List.length_nil]; omega, trivial⟩⟩
  unfold desc38
  mstep storeConstCell_spec
  mstep storeConstCell_spec (k := S)
  mstep storeWordDeref_spec (v := BitVec.ofNat w h) (p := S) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w k) (p := S) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w a) (p := S) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w b) (p := S) (by hread) (by hread)
  mstep addConstCell_spec (a := S) (by hread)
  mstep addConstCell_spec (a := 0) (by hread)
  refine MemSpec.mono (loopE_spec lay' wf (cD := cD) (cC := cC) (o0 := o0) (g₀ := ⟨[⟨h, k, a, b⟩], []⟩)
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ C1 run rfl (by simp only; omega)) ?_
  · exact rep.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd []
  · simp only [List.length_singleton]
    hread
  · simp only [List.length_singleton, mul_one]
    hread
  · simp only [List.length_nil, Nat.add_zero]
    hread
  · intro j hj
    simp at hj
  · simp only [StkRepT, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨⟨by hread, by hread, by hread, by hread⟩, trivial⟩
  · rintro c m' ⟨R', O', hc⟩
    have o0' : Only (DescWr L W S H O o0 (desc st.dict h k a b).1.length) m m' := by
      refine Only.trans ?_ O'
      intro i fi hi
      unfold DescWr at hi
      hrd []
    refine ⟨fun j hj ↦ R'.out j hj, fun j hj ↦ o0' _ (by omega) (by unfold DescWr; omega),
      R'.len, R'.dict, o0', by omega⟩

public theorem desc38_realFree (L : DictLayout38) (W S O : ℕ) :
    (desc38 L W S O).RealFree = true := rfl

public theorem desc38_safe (U : Catalogue w) (lay : DescLay38 w L W S H O cap) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    {h k a b o0 : ℕ} (hH : h ≤ H) {x y : List Bool} (ha : Rep st.dict h k a x)
    (hb : Rep st.dict h k b y) (room : o0 + (desc st.dict h k a b).1.length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k)
    (c6 : Holds m (W + 6) a) (c7 : Holds m (W + 7) b) : SafeAtG U (desc38 L W S O) m :=
  SafeAtG.of_realFree_memSpec (desc38_realFree L W S O)
    (desc38_spec lay rep wf hH ha hb room c2 c4 c5 c6 c7)

public theorem desc38_rows {d : List DEnt} {fr : ℕ} (wf : WF d fr) {v v' : ℕ → Bool}
    {h k a b : ℕ} (ha : Rep d h k a (blk v h k)) (hb : Rep d h k b (blk v' h k)) :
    (desc d h k a b).1 = (List.range' (k * 2 ^ h) (2 ^ h)).filter (fun i => v i != v' i) ∧
      (desc d h k a b).2 ≤ 1 + 2 * h * (desc d h k a b).1.length :=
  desc_spec wf h ha hb

end Main

@[expose] public def descRows (d : List DEnt) (H : ℕ) : List ℕ → List ℕ
  | a :: b :: rest => (desc d H 0 a b).1 ++ descRows d H (b :: rest)
  | _ => []

@[expose] public def pairD (d : List DEnt) (H : ℕ) (ids : List ℕ) (i : ℕ) : List ℕ × ℕ :=
  desc d H 0 (ids.getD i 0) (ids.getD (i + 1) 0)

@[expose] public def rowsUpTo (d : List DEnt) (H : ℕ) (ids : List ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => rowsUpTo d H ids i ++ (pairD d H ids i).1

@[expose] public def visUpTo (d : List DEnt) (H : ℕ) (ids : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => visUpTo d H ids i + (pairD d H ids i).2

theorem pairD_succ (d : List DEnt) (H a : ℕ) (l : List ℕ) (i : ℕ) :
    pairD d H (a :: l) (i + 1) = pairD d H l i := by
  simp [pairD]

theorem rowsUpTo_cons (d : List DEnt) (H a : ℕ) (l : List ℕ) : ∀ i,
    rowsUpTo d H (a :: l) (i + 1) = (pairD d H (a :: l) 0).1 ++ rowsUpTo d H l i
  | 0 => by simp [rowsUpTo]
  | i + 1 => by
    rw [rowsUpTo, rowsUpTo_cons d H a l i, pairD_succ, rowsUpTo, List.append_assoc]

theorem visUpTo_cons (d : List DEnt) (H a : ℕ) (l : List ℕ) : ∀ i,
    visUpTo d H (a :: l) (i + 1) = (pairD d H (a :: l) 0).2 + visUpTo d H l i
  | 0 => by simp [visUpTo]
  | i + 1 => by
    rw [visUpTo, visUpTo_cons d H a l i, pairD_succ, visUpTo, Nat.add_assoc]

public theorem rowsUpTo_all (d : List DEnt) (H : ℕ) : ∀ ids : List ℕ,
    rowsUpTo d H ids (ids.length - 1) = descRows d H ids ∧
      visUpTo d H ids (ids.length - 1) = descAll d H ids
  | [] => by simp [rowsUpTo, visUpTo, descRows, descAll]
  | [a] => by simp [rowsUpTo, visUpTo, descRows, descAll]
  | a :: b :: rest => by
    obtain ⟨e1, e2⟩ := rowsUpTo_all d H (b :: rest)
    simp only [List.length_cons, Nat.add_sub_cancel] at e1 e2 ⊢
    rw [rowsUpTo_cons, visUpTo_cons, e1, e2]
    simp [pairD, descRows, descAll]

theorem rowsUpTo_mono (d : List DEnt) (H : ℕ) (ids : List ℕ) {i : ℕ} :
    ∀ {j : ℕ}, i ≤ j → (rowsUpTo d H ids i).length ≤ (rowsUpTo d H ids j).length
  | 0, h => by obtain rfl : i = 0 := by omega
               exact le_rfl
  | j + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · rw [rowsUpTo, List.length_append]
      have := rowsUpTo_mono d H ids (i := i) (j := j) (by omega)
      omega

theorem visUpTo_mono (d : List DEnt) (H : ℕ) (ids : List ℕ) {i : ℕ} :
    ∀ {j : ℕ}, i ≤ j → visUpTo d H ids i ≤ visUpTo d H ids j
  | 0, h => by obtain rfl : i = 0 := by omega
               exact le_rfl
  | j + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · rw [visUpTo]
      have := visUpTo_mono d H ids (i := i) (j := j) (by omega)
      omega

public structure AllLay38 (w : ℕ) (L : DictLayout38) (W S H O cap R0 N : ℕ) : Prop where
  d : DescLay38 w L W S H O cap
  ws : W + 13 ≤ S
  ar : R0 + N ≤ O

@[expose] public def AllWr (L : DictLayout38) (W S H O o0 n i : ℕ) : Prop :=
  DescWr L W S H O o0 n i ∨ (W + 11 ≤ i ∧ i < W + 13)

@[expose] public def allBody (L : DictLayout38) (W S O H : ℕ) : Stmt :=
  .seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5))
  (.seq (derefWordCell (W + 12) 0 (W + 6))
  (.seq (derefWordCell (W + 12) 1 (W + 7))
  (.seq (desc38 L W S O)
  (.seq (addConstCell (W + 12) (W + 12) 1) (subConstCell (W + 11) (W + 11) 1))))))

@[expose] public def descAll38 (L : DictLayout38) (W S O R0 H : ℕ) : Stmt :=
  .seq (storeConstCell R0 (W + 12)) (whileCell (W + 11) (allBody L W S O H))

@[expose] public def AllInv {w : ℕ} (L : DictLayout38) (W S H O o0 R0 np n : ℕ) (ids : List ℕ)
    (m₀ : Mem w) (st : PState) (cD cC : ℕ) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ np ∧ DictRep38 L m st cD cC ∧ Holds m (W + 11) (np - i) ∧ Holds m (W + 12) (R0 + i) ∧
    Holds m (W + 2) (o0 + (rowsUpTo st.dict H ids i).length) ∧
    OutRep m (O + o0) (rowsUpTo st.dict H ids i) ∧ Only (AllWr L W S H O o0 n) m₀ m

section All
variable {w : ℕ} {L : DictLayout38} {W S H O cap R0 : ℕ}

set_option maxHeartbeats 8000000 in

public theorem descAll38_spec {ids : List ℕ} {np o0 : ℕ}
    (lay : AllLay38 w L W S H O cap R0 (np + 1)) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (hlen : ids.length = np + 1)
    (hid : ∀ a ∈ ids, RepOK st.dict H 0 a)
    (har : ∀ i (hi : i < ids.length), Holds m (R0 + i) ids[i])
    (room : o0 + (descRows st.dict H ids).length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c11 : Holds m (W + 11) np) :
    MemSpec (descAll38 L W S O R0 H) m fun c m' ↦
      (∀ j (hj : j < (descRows st.dict H ids).length),
        Holds m' (O + o0 + j) (descRows st.dict H ids)[j]) ∧
      (∀ j, j < o0 → m' (BitVec.ofNat w (O + j)) = m (BitVec.ofNat w (O + j))) ∧
      Holds m' (W + 2) (o0 + (descRows st.dict H ids).length) ∧
      DictRep38 L m' st cD cC ∧
      Only (AllWr L W S H O o0 (descRows st.dict H ids).length) m m' ∧
      c ≤ 225 * descAll st.dict H ids + 100 * np + 6 := by
  obtain ⟨eR, eV⟩ := rowsUpTo_all st.dict H ids
  rw [hlen, Nat.add_sub_cancel] at eR eV
  rw [← eR] at room
  rw [← eR, ← eV]
  set n := (rowsUpTo st.dict H ids np).length with hn
  have dl := lay.d
  have okk := dl.ok
  obtain ⟨⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ho, ws0, sk, hb⟩, ws, ar⟩ := lay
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
  unfold descAll38
  mstep storeConstCell_spec (k := R0)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (AllInv L W S H O o0 R0 np n ids m st cD cC) (fun i ↦ np - i)
    (fun i ↦ 225 * (visUpTo st.dict H ids np - visUpTo st.dict H ids i) + 100 * (np - i))
    (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, rep.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [], by hread,
      by hread, by simp only [rowsUpTo, List.length_nil, Nat.add_zero]; hread,
      fun j hj ↦ by simp [rowsUpTo] at hj, fun i fi hi ↦ by
        unfold AllWr DescWr at hi; hrd []⟩) ?_
  · rintro i m' ⟨-, -, h11, -⟩
    exact ⟨_, h11⟩
  · rintro i m1 v ⟨hi, R1, h11, h12, h2, hO, o⟩ hv hz
    have hlt : i < np := by
      by_contra hc
      rw [show np - i = 0 by omega] at h11
      rw [h11] at hv
      exact hz (by simpa using (Value.word.inj (Option.some.inj hv)).symm)
    obtain ⟨xa, ha⟩ := gid i (by omega)
    obtain ⟨xb, hb'⟩ := gid (i + 1) (by omega)
    have na : ¬ AllWr L W S H O o0 n (R0 + i) := by unfold AllWr DescWr; omega
    have nb : ¬ AllWr L W S H O o0 n (R0 + i + 1) := by unfold AllWr DescWr; omega
    have ai : Holds m1 (R0 + i) (ids.getD i 0) :=
      (o _ (by omega) na).trans (by have := gar i (by omega); hread)
    have bi : Holds m1 (R0 + i + 1) (ids.getD (i + 1) 0) :=
      (o _ (by omega) nb).trans (by have := gar (i + 1) (by omega); hread)
    have rmono := rowsUpTo_mono st.dict H ids (i := i + 1) (j := np) (by omega)
    have vmono := visUpTo_mono st.dict H ids (i := i + 1) (j := np) (by omega)
    simp only [rowsUpTo, pairD, List.length_append] at rmono
    simp only [visUpTo, pairD] at vmono
    unfold allBody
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
    mstep addConstCell_spec (a := R0 + i) (by rw [s12]; hread)
    mlast subConstCell_spec (a := np - i) (by hrd [s11])
    refine ⟨i + 1, ⟨by omega, R2.congr okk fun i fi ho ↦ by unfold Owned38 at ho; hrd [],
      ?_, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [show np - (i + 1) = np - i - 1 by omega]; hread
    · hread
    · simp only [rowsUpTo, List.length_append]
      have := len2
      simp only [pairD]
      rw [← Nat.add_assoc]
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
    · refine o.trans (Only.trans (m₂ := m2) ?_ ?_)
      · refine Only.trans ?_ (O2.mono fun j hj ↦ Or.inl ?_)
        · intro j fj hj
          unfold AllWr DescWr at hj
          hrd []
        · unfold DescWr at hj ⊢
          omega
      · intro j fj hj
        unfold AllWr DescWr at hj
        hrd []
    · simp only [visUpTo, pairD]
      have : 225 * (visUpTo st.dict H ids np - visUpTo st.dict H ids i) =
          225 * (visUpTo st.dict H ids np - (visUpTo st.dict H ids i +
            (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).2)) +
          225 * (desc st.dict H 0 (ids.getD i 0) (ids.getD (i + 1) 0)).2 := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  · rintro c m' ⟨i, ⟨hi, R', h11, h12, h2, hO, o⟩, hz, hc⟩
    have ei : i = np := by
      by_contra hc'
      rw [h11] at hz
      exact ofNat_word_ne_zero (by omega : 0 < np - i) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ei
    refine ⟨fun j hj ↦ hO j hj, fun j hj ↦ ?_, h2, R', ?_, ?_⟩
    · exact (o _ (by omega) (by unfold AllWr DescWr; omega)).trans (by hrd [])
    · refine Only.trans ?_ o
      intro j fj hj
      unfold AllWr DescWr at hj
      hrd []
    · have : visUpTo st.dict H ids 0 = 0 := rfl
      omega

public theorem descAll38_realFree (L : DictLayout38) (W S O R0 H : ℕ) :
    (descAll38 L W S O R0 H).RealFree = true := rfl

public theorem descAll38_safe (U : Catalogue w) {ids : List ℕ} {np o0 : ℕ}
    (lay : AllLay38 w L W S H O cap R0 (np + 1)) {m : Mem w}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (hlen : ids.length = np + 1) (hid : ∀ a ∈ ids, RepOK st.dict H 0 a)
    (har : ∀ i (hi : i < ids.length), Holds m (R0 + i) ids[i])
    (room : o0 + (descRows st.dict H ids).length ≤ cap)
    (c2 : Holds m (W + 2) o0) (c11 : Holds m (W + 11) np) :
    SafeAtG U (descAll38 L W S O R0 H) m :=
  SafeAtG.of_realFree_memSpec (descAll38_realFree L W S O R0 H)
    (descAll38_spec lay rep wf hlen hid har room c2 c11)

end All

@[expose] public def dL : DictLayout38 :=
  { b := 4, X := 32, Cd := 40, Cc := 57, Bd := 74, capD := 100, Bc := 474, capC := 1,
    inv := 478, capI := 16 }

public theorem dL_lay {w : ℕ} (hw : 12 ≤ w) : AllLay38 w dL 11 24 1 3 8 0 3 := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  exact ⟨⟨⟨by simp [dL], by simp [dL], by simp [dL], by simp [dL], by simp [dL],
    by simp [dL]; omega, by simp [dL]; omega, by simp [dL]⟩, by omega, by omega, by simp [dL],
    by simp [dL]⟩, by omega, by omega⟩

@[expose] public def descSt : PState := ⟨[⟨1, 0, 1, 1, 2⟩, ⟨1, 0, 1, 0, 1⟩], [], 3⟩

public theorem demo_intern3 : internPair 1 0 1 1 demoSt1 = (2, descSt) := rfl
public theorem demo_desc : desc descSt.dict 1 0 1 2 = ([1], 3) := rfl
public theorem demo_rows : descRows descSt.dict 1 [1, 2, 0] = [1, 0, 1] := rfl
public theorem demo_all : descAll descSt.dict 1 [1, 2, 0] = 6 := rfl

public theorem descSt_wf : WF descSt.dict descSt.fresh :=
  ⟨by decide, by decide, by decide, by decide⟩

@[expose] public def descDemo : Stmt :=
  .seq (dictInit38 dL)
  (.seq (storeConstCell 1 40)
  (.seq (storeConstCell 0 41)
  (.seq (storeConstCell 1 42)
  (.seq (storeConstCell 0 43)
  (.seq (internPair38 dL)
  (.seq (storeConstCell 1 40)
  (.seq (storeConstCell 0 41)
  (.seq (storeConstCell 1 42)
  (.seq (storeConstCell 1 43)
  (.seq (internPair38 dL)
  (.seq (storeConstCell 0 13)
  (.seq (storeConstCell 1 15)
  (.seq (storeConstCell 0 16)
  (.seq (storeConstCell 1 17)
  (.seq (storeConstCell 2 18)
  (.seq (desc38 dL 11 24 3)
  (.seq (storeConstCell 1 0)
  (.seq (storeConstCell 2 1)
  (.seq (storeConstCell 0 2)
  (.seq (storeConstCell 2 22) (descAll38 dL 11 24 3 0 1)))))))))))))))))))))

local macro "dn" : tactic => `(tactic| first
  | omega
  | (simp [dL, PState.empty, demoSt1, descSt, InRange] <;> omega)
  | simp [dL, PState.empty, demoSt1, descSt, InRange])

local macro "dcg " R:term : tactic => `(tactic| exact ($R).congr (dL_lay (by omega)).d.ok
  fun i fi ho ↦ by
    simp only [Owned38, dL] at ho
    rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other])

set_option maxHeartbeats 4000000 in

public theorem descDemo_spec {w : ℕ} (hw : 12 ≤ w) (m : Mem w) :
    MemSpec descDemo m fun _ m' ↦ Holds m' 3 1 ∧ Holds m' 4 1 ∧ Holds m' 5 0 ∧ Holds m' 6 1 ∧
      Holds m' 13 4 ∧ ∃ cD, DictRep38 dL m' descSt cD 1 := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  have lay := dL_lay hw
  have ok := lay.d.ok
  unfold descDemo
  refine MemSpec.bind (dictInit38_spec ok (by dn) (by dn) (by dn)) ?_
  rintro c0 m0 ⟨R0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (internPair38_spec (h := 1) (k := 0) (l := 1) (r := 0) ok (by dcg R0)
    (by dn) (by dn) (by dn) (by show Holds _ 40 1; hread) (by show Holds _ 41 0; hread)
    (by show Holds _ 42 1; hread) (by show Holds _ 43 0; hread)) ?_
  rintro c1 m1 ⟨cD1, -, R1, -, hi1, -, -, -, -, -, -⟩
  rw [demo_intern1] at R1
  have hi1' : cD1 ≤ 17 := by simpa [dL] using hi1
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (internPair38_spec (h := 1) (k := 0) (l := 1) (r := 1) ok (by dcg R1)
    (by dn) (by simp only [dL]; omega) (by dn) (by show Holds _ 40 1; hread)
    (by show Holds _ 41 0; hread) (by show Holds _ 42 1; hread) (by show Holds _ 43 1; hread)) ?_
  rintro c2 m2 ⟨cD2, -, R2, -, -, -, -, -, -, -, -⟩
  rw [demo_intern3] at R2
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  have ha : Rep descSt.dict 1 0 1 ([true] ++ [false]) :=
    .node 0 0 ⟨1, 0, 1, 0, 1⟩ [true] [false] (by simp [descSt]) rfl rfl (.leaf1 _) (.leaf0 _)
  have hb : Rep descSt.dict 1 0 2 ([true] ++ [true]) :=
    .node 0 0 ⟨1, 0, 1, 1, 2⟩ [true] [true] (by simp [descSt]) rfl rfl (.leaf1 _) (.leaf1 _)
  refine MemSpec.bind (desc38_spec (o0 := 0) lay.d (by dcg R2) descSt_wf (h := 1) (k := 0)
    le_rfl ha hb (by rw [demo_desc]; simp) (by show Holds _ 13 0; hread)
    (by show Holds _ 15 1; hread) (by show Holds _ 16 0; hread) (by show Holds _ 17 1; hread)
    (by show Holds _ 18 2; hread)) ?_
  rintro c3 m3 ⟨rows3, -, len3, R3, -, -⟩
  rw [demo_desc] at rows3 len3
  have r3 : Holds m3 3 1 := rows3 0 (by simp)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.mono (descAll38_spec (ids := [1, 2, 0]) (np := 2) (o0 := 1) lay
    (by dcg R3) descSt_wf rfl (fun a ha' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl
      · exact ⟨_, ha⟩
      · exact ⟨_, hb⟩
      · exact ⟨_, rep_zero _ 1 0⟩)
    (fun i hi ↦ by
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · show Holds _ 0 1; hread
      · show Holds _ 1 2; hread
      · show Holds _ 2 0; hread)
    (by rw [demo_rows]; simp) (by show Holds _ 13 1; hread) (by show Holds _ 22 2; hread)) ?_
  rintro c m' ⟨rows, old, len, R', -, -⟩
  rw [demo_rows] at rows len
  refine ⟨?_, rows 0 (by simp), rows 1 (by simp), rows 2 (by simp), len, cD2, R'⟩
  have := old 0 (by omega)
  simp only [Nat.add_zero] at this
  show m' (BitVec.ofNat w 3) = _
  rw [this]
  hread

#print axioms wstep_run
#print axioms desc_rows_lt
#print axioms desc_depth
#print axioms cok_wstep
#print axioms popE_spec
#print axioms eqE_spec
#print axioms leafE_spec
#print axioms innerE_spec
#print axioms bodyE_spec
#print axioms loopE_spec
#print axioms desc38_spec
#print axioms desc38_safe
#print axioms desc38_rows
#print axioms rowsUpTo_all
#print axioms descAll38_spec
#print axioms descAll38_safe
#print axioms descDemo_spec

end BeyondImp038DescMachine
