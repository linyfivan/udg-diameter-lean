module

public import BeyondImp038DictAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038OrMachine
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict

public structure Frm where
  h : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  ph : ℕ
  ar : ℕ
  br : ℕ
  l : ℕ

public structure Cfg where
  stk : List Frm
  st : PState
  ret : ℕ

@[expose] public def newFrm (h k a b : ℕ) : Frm := ⟨h, k, a, b, 0, 0, 0, 0⟩

@[expose] public def fstep : Cfg → Cfg
  | ⟨[], st, ret⟩ => ⟨[], st, ret⟩
  | ⟨f :: rest, st, ret⟩ =>
    if f.ph = 0 then
      match cLook f.h f.k f.a f.b st.cache with
      | some u => ⟨rest, st, u⟩
      | none =>
        if f.h = 0 then ⟨rest, addCache 0 f.k f.a f.b (bitOr f.a f.b) st, bitOr f.a f.b⟩
        else
          ⟨newFrm (f.h - 1) (2 * f.k) (kids st.dict f.h f.k f.a).1 (kids st.dict f.h f.k f.b).1 ::
            ⟨f.h, f.k, f.a, f.b, 1, (kids st.dict f.h f.k f.a).2, (kids st.dict f.h f.k f.b).2,
              f.l⟩ :: rest, st, ret⟩
    else if f.ph = 1 then
      ⟨newFrm (f.h - 1) (2 * f.k + 1) f.ar f.br :: ⟨f.h, f.k, f.a, f.b, 2, f.ar, f.br, ret⟩ :: rest,
        st, ret⟩
    else
      ⟨rest, addCache f.h f.k f.a f.b (internPair f.h f.k f.l ret st).1
        (internPair f.h f.k f.l ret st).2, (internPair f.h f.k f.l ret st).1⟩

public theorem fstep_nil (st : PState) (ret : ℕ) : fstep ⟨[], st, ret⟩ = ⟨[], st, ret⟩ := rfl

public theorem fstep_run (h : ℕ) : ∀ (k a b : ℕ) (st : PState) (rest : List Frm) (ret : ℕ),
    ∃ n, n ≤ 3 * (orRec h k a b st).cnt ∧
      fstep^[n] ⟨newFrm h k a b :: rest, st, ret⟩ =
        ⟨rest, (orRec h k a b st).st, (orRec h k a b st).out⟩ := by
  induction h with
  | zero =>
    intro k a b st rest ret
    refine ⟨1, ?_, ?_⟩
    · cases hc : cLook 0 k a b st.cache <;> simp [orRec, hc]
    · cases hc : cLook 0 k a b st.cache <;> simp [orRec, hc, fstep, newFrm]
  | succ h ih =>
    intro k a b st rest ret
    cases hc : cLook (h + 1) k a b st.cache with
    | some u =>
      refine ⟨1, by simp [orRec, hc], ?_⟩
      simp [orRec, hc, fstep, newFrm]
    | none =>
      set A := kids st.dict (h + 1) k a with hA
      set B := kids st.dict (h + 1) k b with hB
      obtain ⟨n0, hn0, e0⟩ := ih (2 * k) A.1 B.1 st (⟨h + 1, k, a, b, 1, A.2, B.2, 0⟩ :: rest) ret
      set r0 := orRec h (2 * k) A.1 B.1 st with hr0
      obtain ⟨n1, hn1, e1⟩ := ih (2 * k + 1) A.2 B.2 r0.st
        (⟨h + 1, k, a, b, 2, A.2, B.2, r0.out⟩ :: rest) r0.out
      set r1 := orRec h (2 * k + 1) A.2 B.2 r0.st with hr1
      have eR : orRec (h + 1) k a b st =
          ⟨(internPair (h + 1) k r0.out r1.out r1.st).1,
            addCache (h + 1) k a b (internPair (h + 1) k r0.out r1.out r1.st).1
              (internPair (h + 1) k r0.out r1.out r1.st).2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [orRec, hc]
        rfl
      refine ⟨1 + (n1 + (1 + (n0 + 1))), by rw [eR]; dsimp only; omega, ?_⟩
      have s1 : fstep ⟨newFrm (h + 1) k a b :: rest, st, ret⟩ =
          ⟨newFrm h (2 * k) A.1 B.1 :: ⟨h + 1, k, a, b, 1, A.2, B.2, 0⟩ :: rest, st, ret⟩ := by
        simp [fstep, newFrm, hc, hA, hB]
      have s2 : fstep ⟨⟨h + 1, k, a, b, 1, A.2, B.2, 0⟩ :: rest, r0.st, r0.out⟩ =
          ⟨newFrm h (2 * k + 1) A.2 B.2 :: ⟨h + 1, k, a, b, 2, A.2, B.2, r0.out⟩ :: rest, r0.st,
            r0.out⟩ := by
        simp [fstep]
      have s3 : fstep ⟨⟨h + 1, k, a, b, 2, A.2, B.2, r0.out⟩ :: rest, r1.st, r1.out⟩ =
          ⟨rest, (orRec (h + 1) k a b st).st, (orRec (h + 1) k a b st).out⟩ := by
        rw [eR]; simp [fstep]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply]
      simp only [Function.iterate_one]
      rw [s1, e0, s2, e1, s3]

@[expose] public def NodeIn (H h k : ℕ) : Prop := h ≤ H ∧ k < 2 ^ (H - h)

@[expose] public def RepOK (d : List DEnt) (h k a : ℕ) : Prop := ∃ x, Rep d h k a x

public structure FrmOK (H : ℕ) (d : List DEnt) (f : Frm) : Prop where
  node : NodeIn H f.h f.k
  a : RepOK d f.h f.k f.a
  b : RepOK d f.h f.k f.b
  ph : f.ph ≤ 2
  kid : f.ph ≠ 0 → 1 ≤ f.h ∧ RepOK d (f.h - 1) (2 * f.k + 1) f.ar ∧
    RepOK d (f.h - 1) (2 * f.k + 1) f.br
  left : f.ph = 2 → RepOK d (f.h - 1) (2 * f.k) f.l

@[expose] public def Link (c p : Frm) : Prop :=
  c.h + 1 = p.h ∧ ((p.ph = 1 ∧ c.k = 2 * p.k) ∨ (p.ph = 2 ∧ c.k = 2 * p.k + 1))

@[expose] public def Chain : List Frm → Prop
  | c :: p :: rest => Link c p ∧ Chain (p :: rest)
  | _ => True

@[expose] public def RetOK (d : List DEnt) : List Frm → ℕ → Prop
  | [], _ => True
  | f :: _, r => (f.ph = 1 → RepOK d (f.h - 1) (2 * f.k) r) ∧
      (f.ph = 2 → RepOK d (f.h - 1) (2 * f.k + 1) r)

public structure CfgOK (H : ℕ) (g : Cfg) : Prop where
  wf : WF g.st.dict g.st.fresh
  cache : ∀ c ∈ g.st.cache, RepOK g.st.dict c.h c.k c.u
  frames : ∀ f ∈ g.stk, FrmOK H g.st.dict f
  chain : Chain g.stk
  ret : RetOK g.st.dict g.stk g.ret

theorem RepOK.mono {d d' : List DEnt} (hs : d ⊆ d') {h k a : ℕ} (hr : RepOK d h k a) :
    RepOK d' h k a := let ⟨x, hx⟩ := hr; ⟨x, rep_mono hs hx⟩

theorem FrmOK.mono {H : ℕ} {d d' : List DEnt} (hs : d ⊆ d') {f : Frm} (hf : FrmOK H d f) :
    FrmOK H d' f :=
  ⟨hf.node, hf.a.mono hs, hf.b.mono hs, hf.ph,
    fun h ↦ let ⟨h1, h2, h3⟩ := hf.kid h; ⟨h1, h2.mono hs, h3.mono hs⟩,
    fun h ↦ (hf.left h).mono hs⟩

theorem chain_tail {f : Frm} {rest : List Frm} (h : Chain (f :: rest)) : Chain rest := by
  cases rest with
  | nil => trivial
  | cons p rest => exact h.2

theorem chain_head {f f' : Frm} {rest : List Frm} (h : Chain (f :: rest)) (e1 : f'.h = f.h)
    (e2 : f'.k = f.k) : Chain (f' :: rest) := by
  cases rest with
  | nil => trivial
  | cons p rest => exact ⟨⟨by rw [e1]; exact h.1.1, by rw [e2]; exact h.1.2⟩, h.2⟩

public theorem chain_depth {H : ℕ} :
    ∀ (rest : List Frm) (f : Frm), Chain (f :: rest) → (∀ g ∈ f :: rest, g.h ≤ H) →
      f.h + rest.length ≤ H := by
  intro rest
  induction rest with
  | nil => intro f _ hh; simpa using hh f (List.mem_cons_self ..)
  | cons p rest ih =>
    intro f hc hh
    have := ih p hc.2 (fun g hg ↦ hh g (List.mem_cons_of_mem _ hg))
    have := hc.1.1
    simp only [List.length_cons]
    omega

theorem cLook_some' {h k a b u : ℕ} {cs : List CEnt} (hs : cLook h k a b cs = some u) :
    ∃ c ∈ cs, c.h = h ∧ c.k = k ∧ c.u = u := by
  induction cs with
  | nil => simp [cLook] at hs
  | cons c cs ih =>
    simp only [cLook] at hs
    split_ifs at hs with hc
    · exact ⟨c, List.mem_cons_self .., hc.1, hc.2.1, Option.some.inj hs⟩
    · obtain ⟨c', hc', h1⟩ := ih hs; exact ⟨c', List.mem_cons_of_mem _ hc', h1⟩

theorem repOK_kids {d : List DEnt} {fr : ℕ} (wf : WF d fr) {h k a : ℕ}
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

theorem repOK_bitOr (d : List DEnt) (k a b : ℕ) : RepOK d 0 k (bitOr a b) := by
  unfold bitOr
  split_ifs
  · exact ⟨_, .leaf1 k⟩
  · exact ⟨_, .leaf0 k⟩

theorem nodeIn_child {H h k : ℕ} (hn : NodeIn H (h + 1) k) :
    NodeIn H h (2 * k) ∧ NodeIn H h (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := hn
  have e : H - h = (H - (h + 1)) + 1 := by omega
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> rw [e, pow_succ] <;> omega

theorem cfgOK_pop {H : ℕ} {f : Frm} {rest : List Frm} {st st' : PState} {ret u : ℕ}
    (ok : CfgOK H ⟨f :: rest, st, ret⟩) (wf : WF st'.dict st'.fresh) (sub : st.dict ⊆ st'.dict)
    (cache : ∀ c ∈ st'.cache, RepOK st'.dict c.h c.k c.u) (hu : RepOK st'.dict f.h f.k u) :
    CfgOK H ⟨rest, st', u⟩ where
  wf := wf
  cache := cache
  frames := fun g hg ↦ (ok.frames g (List.mem_cons_of_mem _ hg)).mono sub
  chain := chain_tail ok.chain
  ret := by
    have hc := ok.chain
    cases rest with
    | nil => trivial
    | cons p rest =>
      obtain ⟨⟨e1, e2⟩, -⟩ := hc
      have e3 : p.h - 1 = f.h := by omega
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases e2 with ⟨-, e⟩ | ⟨h, -⟩
        · rw [e3, ← e]; exact hu
        · omega
      · rcases e2 with ⟨h, -⟩ | ⟨-, e⟩
        · omega
        · rw [e3, ← e]; exact hu

public theorem cfgOK_fstep {H : ℕ} {g : Cfg} (ok : CfgOK H g) : CfgOK H (fstep g) := by
  obtain ⟨stk, st, ret⟩ := g
  cases stk with
  | nil => exact ok
  | cons f rest =>
    obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
    have fo := ok.frames _ (List.mem_cons_self ..)
    have wf := ok.wf
    by_cases p0 : ph = 0
    · subst p0
      cases hc : cLook h k a b st.cache with
      | some u =>
        have e : fstep ⟨⟨h, k, a, b, 0, ar, br, l⟩ :: rest, st, ret⟩ = ⟨rest, st, u⟩ := by
          simp [fstep, hc]
        rw [e]
        obtain ⟨c, hcm, rfl, rfl, rfl⟩ := cLook_some' hc
        exact cfgOK_pop ok wf (fun _ h ↦ h) ok.cache (ok.cache c hcm)
      | none =>
        cases h with
        | zero =>
          have e : fstep ⟨⟨0, k, a, b, 0, ar, br, l⟩ :: rest, st, ret⟩ =
              ⟨rest, addCache 0 k a b (bitOr a b) st, bitOr a b⟩ := by
            simp [fstep, hc]
          rw [e]
          refine cfgOK_pop ok wf (fun _ h ↦ h) ?_ (repOK_bitOr _ _ _ _)
          intro c hcm
          rcases List.mem_cons.1 hcm with rfl | hcm
          · exact repOK_bitOr _ _ _ _
          · exact ok.cache c hcm
        | succ h =>
          have e : fstep ⟨⟨h + 1, k, a, b, 0, ar, br, l⟩ :: rest, st, ret⟩ =
              ⟨newFrm h (2 * k) (kids st.dict (h + 1) k a).1 (kids st.dict (h + 1) k b).1 ::
                ⟨h + 1, k, a, b, 1, (kids st.dict (h + 1) k a).2, (kids st.dict (h + 1) k b).2,
                  l⟩ :: rest, st, ret⟩ := by
            simp [fstep, hc]
          rw [e]
          obtain ⟨ka1, ka2⟩ := repOK_kids wf fo.a
          obtain ⟨kb1, kb2⟩ := repOK_kids wf fo.b
          obtain ⟨n1, -⟩ := nodeIn_child fo.node
          refine ⟨wf, ok.cache, ?_, ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, chain_head ok.chain rfl rfl⟩,
            ⟨fun h ↦ absurd h (by simp [newFrm]), fun h ↦ absurd h (by simp [newFrm])⟩⟩
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨n1, ka1, kb1, by simp [newFrm], fun h ↦ absurd rfl h,
              fun h ↦ absurd h (by simp [newFrm])⟩
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨fo.node, fo.a, fo.b, by simp, fun _ ↦ ⟨by simp, ka2, kb2⟩,
              fun h ↦ absurd h (by simp)⟩
          · exact ok.frames g (List.mem_cons_of_mem _ hg)
    · have hr := ok.ret
      simp only [RetOK] at hr
      obtain ⟨h1, kar, kbr⟩ := fo.kid p0
      simp only at h1
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at kar kbr hr
      obtain ⟨-, n2⟩ := nodeIn_child fo.node
      by_cases p1 : ph = 1
      · subst p1
        have e : fstep ⟨⟨h' + 1, k, a, b, 1, ar, br, l⟩ :: rest, st, ret⟩ =
            ⟨newFrm h' (2 * k + 1) ar br :: ⟨h' + 1, k, a, b, 2, ar, br, ret⟩ :: rest, st, ret⟩ := by
          simp [fstep]
        rw [e]
        refine ⟨wf, ok.cache, ?_, ⟨⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, chain_head ok.chain rfl rfl⟩,
          ⟨fun h ↦ absurd h (by simp [newFrm]), fun h ↦ absurd h (by simp [newFrm])⟩⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨n2, kar, kbr, by simp [newFrm], fun h ↦ absurd rfl h,
            fun h ↦ absurd h (by simp [newFrm])⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨fo.node, fo.a, fo.b, by simp, fun _ ↦ ⟨by simp, kar, kbr⟩,
            fun _ ↦ by simpa using hr.1 rfl⟩
        · exact ok.frames g (List.mem_cons_of_mem _ hg)
      · have p2 : ph = 2 := by have := fo.ph; simp only at this; omega
        subst p2
        have e : fstep ⟨⟨h' + 1, k, a, b, 2, ar, br, l⟩ :: rest, st, ret⟩ =
            ⟨rest, addCache (h' + 1) k a b (internPair (h' + 1) k l ret st).1
              (internPair (h' + 1) k l ret st).2, (internPair (h' + 1) k l ret st).1⟩ := by
          simp [fstep]
        rw [e]
        obtain ⟨x, hx⟩ := fo.left rfl
        obtain ⟨y, hy⟩ := hr.2 rfl
        simp only [Nat.add_sub_cancel] at hx
        obtain ⟨pw, px, pc, prep, -⟩ := internPair_spec wf hx hy
        refine cfgOK_pop ok pw px.dict.subset ?_ ⟨_, prep⟩
        intro c hcm
        rcases List.mem_cons.1 hcm with rfl | hcm
        · exact ⟨_, prep⟩
        · rw [pc] at hcm
          exact (ok.cache c hcm).mono px.dict.subset

theorem internPair_fresh (h k l r : ℕ) (st : PState) :
    (internPair h k l r st).2.fresh ≤ st.fresh + 1 := by
  unfold internPair
  split_ifs
  · simp
  · cases dLook h k l r st.dict <;> simp

public theorem fstep_fresh (g : Cfg) : g.st.fresh ≤ (fstep g).st.fresh ∧
    (fstep g).st.fresh ≤ g.st.fresh + 1 := by
  obtain ⟨stk, st, ret⟩ := g
  cases stk with
  | nil => simp [fstep_nil]
  | cons f rest =>
    obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
    have hp : ∀ l r, st.fresh ≤ (internPair h k l r st).2.fresh := by
      intro l r; unfold internPair; split_ifs
      · simp
      · cases dLook h k l r st.dict <;> simp
    have := internPair_fresh h k l ret st
    have := hp l ret
    simp only [fstep]
    split_ifs <;> (try split) <;> simp only [addCache] <;> omega

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

public structure OrLay38 (w : ℕ) (L : DictLayout38) (W S H : ℕ) : Prop where
  ok : L.OK w
  ws : W + 9 ≤ S
  sk : S + 8 * (H + 1) ≤ L.X
  hb : H ≤ L.b

public structure FrameRep {w : ℕ} (m : Mem w) (p : ℕ) (f : Frm) : Prop where
  h : Holds m p f.h
  k : Holds m (p + 1) f.k
  a : Holds m (p + 2) f.a
  b : Holds m (p + 3) f.b
  ph : Holds m (p + 4) f.ph
  ar : f.ph ≠ 0 → Holds m (p + 5) f.ar
  br : f.ph ≠ 0 → Holds m (p + 6) f.br
  l : f.ph = 2 → Holds m (p + 7) f.l

@[expose] public def StkRep {w : ℕ} (m : Mem w) (S : ℕ) : List Frm → Prop
  | [] => True
  | f :: rest => FrameRep m (S + 8 * rest.length) f ∧ StkRep m S rest

public structure MRep {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : Cfg) (cD cC : ℕ) :
    Prop where
  dict : DictRep38 L m g.st cD cC
  depth : Holds m W g.stk.length
  ptr : Holds m (W + 1) (S + 8 * g.stk.length)
  ret : Holds m (W + 2) g.ret
  stk : StkRep m S g.stk

@[expose] public def Only {w : ℕ} (P : ℕ → Prop) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → ¬ P i → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

@[expose] public def WrT (L : DictLayout38) (W S T i : ℕ) : Prop :=
  (W ≤ i ∧ i < S) ∨ (T ≤ i ∧ i < L.X + 8) ∨ (L.Cd ≤ i ∧ i < L.Cd + 17) ∨
    (L.Cc ≤ i ∧ i < L.Cc + 17) ∨ (L.Bd ≤ i ∧ i < L.inv + 2 * L.capI)

@[expose] public def Wr38 (L : DictLayout38) (W i : ℕ) : Prop :=
  (W ≤ i ∧ i < L.X + 8) ∨ (L.Cd ≤ i ∧ i < L.Cd + 17) ∨ (L.Cc ≤ i ∧ i < L.Cc + 17) ∨
    (L.Bd ≤ i ∧ i < L.inv + 2 * L.capI)

section Frames
variable {w : ℕ} {P Q : ℕ → Prop} {m m₁ m₂ m₃ : Mem w}

public theorem Only.refl (P : ℕ → Prop) (m : Mem w) : Only P m m := fun _ _ _ ↦ rfl

public theorem Only.trans (h₁ : Only P m₁ m₂) (h₂ : Only P m₂ m₃) : Only P m₁ m₃ :=
  fun i fi ni ↦ (h₂ i fi ni).trans (h₁ i fi ni)

public theorem Only.mono (h : Only P m₁ m₂) (hPQ : ∀ i, P i → Q i) : Only Q m₁ m₂ :=
  fun i fi ni ↦ h i fi fun hp ↦ ni (hPQ i hp)

public theorem Only.upd {a : ℕ} {v : Value w} (h : Only P m₁ m₂) (ha : P a) (fa : a < 2 ^ w) :
    Only P m₁ (cellUpdate m₂ a v) := fun i fi ni ↦
  (cellUpdate_other m₂ v fi fa (fun e ↦ ni (e ▸ ha))).trans (h i fi ni)

public theorem wrT_wr {L : DictLayout38} {W S T i : ℕ} (hS : S ≤ L.X) (hT : W ≤ T)
    (h : WrT L W S T i) : Wr38 L W i := by
  unfold WrT at h; unfold Wr38
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h.1, by omega⟩
  · exact Or.inl ⟨by omega, h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

public theorem FrameRep.congr {p : ℕ} {f : Frm} (h : FrameRep m₁ p f)
    (same : ∀ j, j < 8 → m₂ (BitVec.ofNat w (p + j)) = m₁ (BitVec.ofNat w (p + j))) :
    FrameRep m₂ p f where
  h := by have := same 0 (by omega); simp only [Nat.add_zero] at this; exact this.trans h.h
  k := (same 1 (by omega)).trans h.k
  a := (same 2 (by omega)).trans h.a
  b := (same 3 (by omega)).trans h.b
  ph := (same 4 (by omega)).trans h.ph
  ar := fun e ↦ (same 5 (by omega)).trans (h.ar e)
  br := fun e ↦ (same 6 (by omega)).trans (h.br e)
  l := fun e ↦ (same 7 (by omega)).trans (h.l e)

public theorem StkRep.congr {S : ℕ} :
    ∀ {fs : List Frm}, StkRep m₁ S fs → S + 8 * fs.length ≤ 2 ^ w →
      (∀ i, i < 2 ^ w → S ≤ i → i < S + 8 * fs.length →
        m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i)) → StkRep m₂ S fs
  | [], _, _, _ => trivial
  | f :: rest, ⟨hf, hr⟩, fit, same => by
    simp only [List.length_cons] at fit same
    exact ⟨hf.congr fun j hj ↦ same _ (by omega) (by omega) (by omega),
      StkRep.congr hr (by omega) fun i fi li ui ↦ same i fi li (by omega)⟩

end Frames

@[expose] public def push38 (W : ℕ) : Stmt :=
  .seq (storeWordDeref (W + 4) (W + 1) 0)
  (.seq (storeWordDeref (W + 5) (W + 1) 1)
  (.seq (storeWordDeref (W + 6) (W + 1) 2)
  (.seq (storeWordDeref (W + 7) (W + 1) 3)
  (.seq (storeConstCell 0 (W + 8))
  (.seq (storeWordDeref (W + 8) (W + 1) 4)
  (.seq (addConstCell (W + 1) (W + 1) 8) (addConstCell W W 1)))))))

@[expose] public def pop38 (W : ℕ) : Stmt :=
  .seq (subConstCell (W + 1) (W + 1) 8) (subConstCell W W 1)

@[expose] public def hit38 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (copyWordCell (L.Cc + 6) (W + 2)) (pop38 W)

@[expose] public def leaf38 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (wordOpCells .or (L.Cc + 4) (L.Cc + 2) (L.Cc + 3))
  (.seq (orCacheAdd38 L) (.seq (copyWordCell (L.Cc + 4) (W + 2)) (pop38 W)))

@[expose] public def kidsSave (W : ℕ) (L : DictLayout38) (src dst off : ℕ) : Stmt :=
  .seq (copyWordCell src (L.X + 3))
  (.seq (kids38 L)
  (.seq (copyWordCell (L.X + 4) dst) (storeWordDeref (L.X + 5) (W + 3) off)))

@[expose] public def inner38 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (kidsSave W L (L.Cc + 2) (W + 6) 5)
  (.seq (kidsSave W L (L.Cc + 3) (W + 7) 6)
  (.seq (storeConstCell 1 (W + 8))
  (.seq (storeWordDeref (W + 8) (W + 3) 4)
  (.seq (subConstCell (W + 4) L.Cc 1)
  (.seq (wordOpCells .add (W + 5) (L.Cc + 1) (L.Cc + 1)) (push38 W))))))

@[expose] public def phase0 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (derefWordCell (W + 3) 0 L.Cc)
  (.seq (derefWordCell (W + 3) 1 (L.Cc + 1))
  (.seq (derefWordCell (W + 3) 2 (L.Cc + 2))
  (.seq (derefWordCell (W + 3) 3 (L.Cc + 3))
  (.seq (orCacheLook38 L)
  (iteCell (L.Cc + 5) (iteCell L.Cc (leaf38 W L) (inner38 W L)) (hit38 W L))))))

@[expose] public def phase1 (W : ℕ) : Stmt :=
  .seq (storeWordDeref (W + 2) (W + 3) 7)
  (.seq (storeConstCell 2 (W + 8))
  (.seq (storeWordDeref (W + 8) (W + 3) 4)
  (.seq (derefWordCell (W + 3) 0 (W + 4))
  (.seq (subConstCell (W + 4) (W + 4) 1)
  (.seq (derefWordCell (W + 3) 1 (W + 5))
  (.seq (wordOpCells .add (W + 5) (W + 5) (W + 5))
  (.seq (addConstCell (W + 5) (W + 5) 1)
  (.seq (derefWordCell (W + 3) 5 (W + 6))
  (.seq (derefWordCell (W + 3) 6 (W + 7)) (push38 W))))))))))

@[expose] public def phase2 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (derefWordCell (W + 3) 0 L.Cd)
  (.seq (derefWordCell (W + 3) 1 (L.Cd + 1))
  (.seq (derefWordCell (W + 3) 7 (L.Cd + 2))
  (.seq (copyWordCell (W + 2) (L.Cd + 3))
  (.seq (internPair38 L)
  (.seq (derefWordCell (W + 3) 0 L.Cc)
  (.seq (derefWordCell (W + 3) 1 (L.Cc + 1))
  (.seq (derefWordCell (W + 3) 2 (L.Cc + 2))
  (.seq (derefWordCell (W + 3) 3 (L.Cc + 3))
  (.seq (copyWordCell (L.Cd + 6) (L.Cc + 4))
  (.seq (orCacheAdd38 L)
  (.seq (copyWordCell (L.Cc + 4) (W + 2)) (pop38 W))))))))))))

@[expose] public def body38 (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (subConstCell (W + 3) (W + 1) 8)
  (.seq (derefWordCell (W + 3) 4 (W + 8))
  (iteCell (W + 8) (phase0 W L)
    (.seq (subConstCell (W + 8) (W + 8) 1) (iteCell (W + 8) (phase1 W) (phase2 W L)))))

@[expose] public def orRec38 (L : DictLayout38) (W S : ℕ) : Stmt :=
  .seq (storeConstCell 0 (W + 2))
  (.seq (storeConstCell 0 W)
  (.seq (storeConstCell S (W + 1))
  (.seq (push38 W) (whileCell W (body38 W L)))))

section PushPop
variable {w : ℕ} {m : Mem w}

public theorem push38_spec {W p d h k a b : ℕ} (fit : p + 8 < 2 ^ w) (fitW : W + 9 < 2 ^ w)
    (disj : W + 9 ≤ p) (dC : Holds m W d) (pC : Holds m (W + 1) p) (hC : Holds m (W + 4) h)
    (kC : Holds m (W + 5) k) (aC : Holds m (W + 6) a) (bC : Holds m (W + 7) b) :
    MemSpec (push38 W) m fun c m' ↦ c = 50 ∧ Holds m' W (d + 1) ∧ Holds m' (W + 1) (p + 8) ∧
      FrameRep m' p (newFrm h k a b) ∧
      ∀ i, i < 2 ^ w → i ≠ W → i ≠ W + 1 → i ≠ W + 8 → (i < p ∨ p + 5 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  unfold push38
  mstep storeWordDeref_spec hC pC
  mstep storeWordDeref_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w a) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w b) (by hread) (by hread)
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 0) (by hread) (by hread)
  mstep addConstCell_spec (by hread)
  mlast addConstCell_spec (by hread)
  refine ⟨rfl, by hread, by hread, ⟨by hread, by hread, by hread, by hread, by hread,
    fun e ↦ absurd rfl e, fun e ↦ absurd rfl e, fun e ↦ absurd e (by simp [newFrm])⟩, ?_⟩
  intro i fi n1 n2 n3 n4
  simp (disch := omega) only [cellUpdate_other]

public theorem pop38_spec {W p d : ℕ} (fitW : W + 9 < 2 ^ w) (hd : 1 ≤ d) (hp : 8 ≤ p)
    (dC : Holds m W d) (pC : Holds m (W + 1) p) :
    MemSpec (pop38 W) m fun c m' ↦ c = 12 ∧ Holds m' W (d - 1) ∧ Holds m' (W + 1) (p - 8) ∧
      ∀ i, i < 2 ^ w → i ≠ W → i ≠ W + 1 → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  unfold pop38
  mstep subConstCell_spec pC
  mlast subConstCell_spec (by hread)
  refine ⟨rfl, by hread, by hread, ?_⟩
  intro i fi n1 n2
  simp (disch := omega) only [cellUpdate_other]

end PushPop

section Bounds
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ} {m m' : Mem w}

public theorem repOK_lt (ok : L.OK w) {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    {h k a : ℕ} (hr : RepOK st.dict h k a) : a < 2 ^ L.b := by
  obtain ⟨x, hx⟩ := hr
  have i1 := rep.freshPos
  have i2 := rep.freshCap
  have i3 := ok.idb
  cases hx with
  | leaf0 => omega
  | leaf1 => omega
  | zero => omega
  | node _ _ e _ _ he => have := (rep.ids e he).2; omega

public theorem repOK_leaf {d : List DEnt} {k a : ℕ} (hr : RepOK d 0 k a) : a ≤ 1 := by
  obtain ⟨x, hx⟩ := hr
  cases hx <;> omega

theorem eval_add_nat {a c : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (a + c))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

theorem eval_or_bits {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) :
    evalWordBinary .or (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (bitOr a c))) := by
  interval_cases a <;> interval_cases c <;> simp [evalWordBinary, bitOr]

theorem cache_only (lay : OrLay38 w L W S H) {T cC' : ℕ} (hc : cC' ≤ L.capC)
    (low : Same 0 (L.Cc + 5) m m') (keep : Keeps (L.Cc + 17) L.Bc (L.Bc + 4 * cC') m m') :
    Only (WrT L W S T) m m' := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  intro i fi hi
  unfold WrT at hi
  by_cases h : i < L.Cc + 5
  · exact low i fi (by omega) h
  · exact keep i fi (by omega) (by omega)

theorem intern_only (lay : OrLay38 w L W S H) {T fr : ℕ} (hT : T ≤ L.X) (hfr : fr + 1 < L.capI)
    (s1 : Same 0 L.X m m') (s2 : Same (L.X + 3) (L.Cd + 4) m m') (s3 : Same (L.Cd + 17) L.Bd m m')
    (s5 : Same (L.inv + 2 * fr + 2) (2 ^ w) m m') : Only (WrT L W S T) m m' := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  intro i fi hi
  unfold WrT at hi
  by_cases h1 : i < L.X
  · exact s1 i fi (by omega) h1
  by_cases h2 : i < L.Cd
  · exact s2 i fi (by omega) (by omega)
  by_cases h3 : i < L.Bd
  · exact s3 i fi (by omega) h3
  · exact s5 i fi (by omega) fi

end Bounds

@[expose] public def StepPost {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : Cfg)
    (cD cC dD dC T B : ℕ) : ℕ → Mem w → Prop := fun c m' ↦ ∃ cD' cC',
  MRep L W S m' g cD' cC' ∧ cD ≤ cD' ∧ cD' ≤ cD + dD ∧ cC ≤ cC' ∧ cC' ≤ cC + dC ∧
    Only (WrT L W S T) m m' ∧ c ≤ B

theorem StepPost.pre {w : ℕ} {L : DictLayout38} {W S : ℕ} {m₀ m m' : Mem w} {g : Cfg}
    {cD₀ cC₀ cD cC dD dC dD₀ dC₀ T B B₀ c c' : ℕ} (o : Only (WrT L W S T) m₀ m)
    (hD : cD₀ ≤ cD) (hD' : cD + dD ≤ cD₀ + dD₀) (hC : cC₀ ≤ cC) (hC' : cC + dC ≤ cC₀ + dC₀)
    (h : StepPost L W S m g cD cC dD dC T B c m') (hB : c ≤ B → c' ≤ B₀) :
    StepPost L W S m₀ g cD₀ cC₀ dD₀ dC₀ T B₀ c' m' := by
  obtain ⟨cD', cC', R, h1, h2, h3, h4, o', hc⟩ := h
  exact ⟨cD', cC', R, by omega, by omega, by omega, by omega, o.trans o', hB hc⟩

theorem top_facts {H : ℕ} {f : Frm} {rest : List Frm} {st : PState} {ret : ℕ}
    (C : CfgOK H ⟨f :: rest, st, ret⟩) :
    FrmOK H st.dict f ∧ f.h + rest.length ≤ H :=
  ⟨C.frames _ (List.mem_cons_self ..),
    chain_depth rest f C.chain fun g hg ↦ (C.frames g hg).node.1⟩

section Phase
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

set_option maxHeartbeats 4000000 in
public theorem phase1_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p1 : f.ph = 1)
    (T3 : Holds m (W + 3) (S + 8 * rest.length)) :
    MemSpec (phase1 W) m
      (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC 0 0 (S + 8 * rest.length) 120) := by
  obtain ⟨fo, dep⟩ := top_facts C
  obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
  simp only at p1 dep
  subst p1
  obtain ⟨h1, -, -⟩ := fo.kid (by simp)
  simp only at h1
  have e : fstep ⟨⟨h, k, a, b, 1, ar, br, l⟩ :: rest, st, ret⟩ =
      ⟨newFrm (h - 1) (2 * k + 1) ar br :: ⟨h, k, a, b, 2, ar, br, ret⟩ :: rest, st, ret⟩ := by
    simp [fstep]
  rw [e]
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, -⟩ := FR
  have f5 := f5 (by simp)
  have f6 := f6 (by simp)
  simp only at f0 f1 f2 f3 f4 f5 f6
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold phase1
  mstep storeWordDeref_spec rC T3
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 2) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w h) (by hread) (by hread)
  mstep subConstCell_spec (a := h) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep wordOpCells_spec (by hread) (by hread) eval_add_nat
  mstep addConstCell_spec (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w ar) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w br) (by hread) (by hread)
  refine MemSpec.mono (push38_spec (p := S + 8 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread) (by hread) (by hread) (by hread)
    (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', FN, same⟩
  have e2 : k + k + 1 = 2 * k + 1 := by ring
  rw [e2] at FN
  refine ⟨cD, cC, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, le_rfl, by omega, ?_, by omega⟩
  · refine R.dict.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    rw [same i fi (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · simpa using dC'
  · simp only [List.length_cons]
    rw [show S + 8 * (rest.length + 1 + 1) = S + 8 * (rest.length + 1) + 8 by ring]
    exact pC'
  · exact (same (W + 2) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (by hread)
  · refine ⟨by simpa using FN, ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
    · exact (same (S + 8 * rest.length) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 2) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 3) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 4) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 5) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 6) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    · exact (same (S + 8 * rest.length + 7) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans (by hread)
    refine SR.congr (by omega) fun i fi li ui ↦ ?_
    rw [same i fi (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi hi
    unfold WrT at hi
    rw [same i fi (by omega) (by omega) (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

end Phase

public theorem pow_fit {w : ℕ} {L : DictLayout38} (ok : L.OK w) : 2 * 2 ^ L.b ≤ 2 ^ w := by
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) ok.bw
  rw [pow_succ] at this; omega

public theorem frame_range {w : ℕ} {L : DictLayout38} {W S H : ℕ} (lay : OrLay38 w L W S H)
    {m : Mem w} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) {f : Frm}
    (fo : FrmOK H st.dict f) : InRange L.b (f.h, f.k, f.a, f.b) := by
  refine ⟨?_, ?_, repOK_lt lay.ok rep fo.a, repOK_lt lay.ok rep fo.b⟩
  · exact lt_of_le_of_lt (fo.node.1.trans lay.hb) Nat.lt_two_pow_self
  · exact lt_of_lt_of_le fo.node.2 (Nat.pow_le_pow_right (by norm_num) (by have := lay.hb; omega))

section Phase0
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

set_option maxHeartbeats 4000000 in

public theorem hit38_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC u : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p0 : f.ph = 0)
    (hc : cLook f.h f.k f.a f.b st.cache = some u) (uC : Holds m (L.Cc + 6) u) :
    MemSpec (hit38 W L) m
      (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC 0 0 (S + 8 * rest.length) 16) := by
  obtain ⟨-, dep⟩ := top_facts C
  have e : fstep ⟨f :: rest, st, ret⟩ = ⟨rest, st, u⟩ := by simp [fstep, p0, hc]
  rw [e]
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  obtain ⟨-, SR⟩ := R.stk
  have dC := R.depth
  have pC := R.ptr
  simp only [List.length_cons] at dC pC
  unfold hit38
  mstep copyWordCell_spec uC
  refine MemSpec.mono (pop38_spec (p := S + 8 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD, cC, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, le_rfl, by omega, ?_, by omega⟩
  · refine R.dict.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · simpa using dC'
  · rw [show S + 8 * rest.length = S + 8 * (rest.length + 1) - 8 by omega]; exact pC'
  · exact (same (W + 2) (by omega) (by omega) (by omega)).trans (by hread)
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi hi
    unfold WrT at hi
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 4000000 in

public theorem leaf38_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p0 : f.ph = 0) (h0 : f.h = 0)
    (hc : cLook f.h f.k f.a f.b st.cache = none) (capC : cC + 4 * L.b ≤ L.capC)
    (c1 : Holds m L.Cc f.h) (c2 : Holds m (L.Cc + 1) f.k) (c3 : Holds m (L.Cc + 2) f.a)
    (c4 : Holds m (L.Cc + 3) f.b) :
    MemSpec (leaf38 W L) m (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC 0 (4 * L.b)
      (S + 8 * rest.length) (348 * L.b + 89)) := by
  obtain ⟨fo, dep⟩ := top_facts C
  have hk := frame_range lay R.dict fo
  obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
  simp only at p0 h0 hc c1 c2 c3 c4 dep hk
  subst p0 h0
  have e : fstep ⟨⟨0, k, a, b, 0, ar, br, l⟩ :: rest, st, ret⟩ =
      ⟨rest, addCache 0 k a b (bitOr a b) st, bitOr a b⟩ := by simp [fstep, hc]
  rw [e]
  have ha : a ≤ 1 := repOK_leaf fo.a
  have hb' : b ≤ 1 := repOK_leaf fo.b
  have okk := lay.ok
  have pf := pow_fit okk
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  obtain ⟨-, SR⟩ := R.stk
  have dC := R.depth
  have pC := R.ptr
  simp only [List.length_cons] at dC pC
  have hu : bitOr a b ≤ 1 := by unfold bitOr; split_ifs <;> omega
  unfold leaf38
  mstep wordOpCells_spec c3 c4 (eval_or_bits ha hb')
  refine MemSpec.bind (orCacheAdd38_spec (u := bitOr a b) okk (R.dict.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]) capC hk
    (by omega) (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c2 m2 ⟨cC', R2, lo, hi, -, low, keep, hc2⟩
  have o2' := cache_only (T := S + 8 * rest.length) ⟨okk, ws, sk, hb⟩ (by omega) low keep
  have u2 : Holds m2 (L.Cc + 4) (bitOr a b) :=
    (low.read (i := L.Cc + 4) (by omega) (by omega) (by omega)).trans (by hread)
  have d2 : Holds m2 W (rest.length + 1) :=
    (low.read (i := W) (by omega) (by omega) (by omega)).trans (by hread)
  have p2 : Holds m2 (W + 1) (S + 8 * (rest.length + 1)) :=
    (low.read (i := W + 1) (by omega) (by omega) (by omega)).trans (by hread)
  mstep copyWordCell_spec u2
  refine MemSpec.mono (pop38_spec (p := S + 8 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD, cC', ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, lo, hi, ?_, by omega⟩
  · refine R2.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · simpa using dC'
  · rw [show S + 8 * rest.length = S + 8 * (rest.length + 1) - 8 by omega]; exact pC'
  · exact (same (W + 2) (by omega) (by omega) (by omega)).trans (by hread)
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [low.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · refine Only.trans (m₂ := cellUpdate m (L.Cc + 4) (.word (BitVec.ofNat w (bitOr a b))))
      (Only.upd (Only.refl _ _) (by unfold WrT; omega) (by omega)) (o2'.trans ?_)
    intro i fi hi
    unfold WrT at hi
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 4000000 in

public theorem kidsSave_spec (lay : OrLay38 w L W S H) {m : Mem w} {st : PState} {cD cC : ℕ}
    (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh) {h k x src dst off T : ℕ}
    (hx : x = 0 ∨ ∃ e ∈ st.dict, e.h = h ∧ e.k = k ∧ e.id = x) (xC : Holds m src x)
    (tC : Holds m (W + 3) T) (hsrc' : src < 2 ^ w)
    (hdst : W ≤ dst ∧ dst < W + 3 ∨ W + 3 < dst ∧ dst < S) (hTS : S ≤ T) (hT : T + 8 ≤ L.X)
    (hoff : off < 8) :
    MemSpec (kidsSave W L src dst off) m fun c m' ↦
      Holds m' dst (kids st.dict h k x).1 ∧ Holds m' (T + off) (kids st.dict h k x).2 ∧
      DictRep38 L m' st cD cC ∧ c ≤ 45 ∧
      ∀ i, i < 2 ^ w → i ≠ L.X + 3 → (i < L.X + 4 ∨ L.X + 7 ≤ i) → i ≠ dst → i ≠ T + off →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  unfold kidsSave
  mstep copyWordCell_spec xC
  refine MemSpec.bind (kids38_spec okk (rep.congr okk fun i fi ho ↦ by
    unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]) wf hx (by hread)) ?_
  rintro c1 m1 ⟨k1, k2, R1, keep, hc⟩
  have kp : ∀ i, i < 2 ^ w → (i < L.X + 4 ∨ L.X + 7 ≤ i) →
      m1 (BitVec.ofNat w i) = cellUpdate m (L.X + 3) (.word (BitVec.ofNat w x)) (BitVec.ofNat w i) :=
    fun i fi hi ↦ keep i fi (Nat.zero_le _) hi
  have t1 : Holds m1 (W + 3) T := by hrd [kp]
  mstep copyWordCell_spec k1
  mlast storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict h k x).2) (by hread) (by hread)
  refine ⟨by hrd [], by hrd [], R1.congr okk fun i fi ho ↦ ?_, by omega, ?_⟩
  · unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]
  · intro i fi n1 n2 n3 n4
    simp (disch := omega) only [cellUpdate_other]
    rw [kp i fi n2]
    simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 8000000 in

public theorem inner38_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p0 : f.ph = 0) (hpos : f.h ≠ 0)
    (hc : cLook f.h f.k f.a f.b st.cache = none) (T3 : Holds m (W + 3) (S + 8 * rest.length))
    (c1 : Holds m L.Cc f.h) (c2 : Holds m (L.Cc + 1) f.k) (c3 : Holds m (L.Cc + 2) f.a)
    (c4 : Holds m (L.Cc + 3) f.b) :
    MemSpec (inner38 W L) m (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC 0 0
      (S + 8 * rest.length) 170) := by
  obtain ⟨fo, dep⟩ := top_facts C
  obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
  simp only at p0 hpos hc c1 c2 c3 c4 dep
  subst p0
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have e : fstep ⟨⟨h' + 1, k, a, b, 0, ar, br, l⟩ :: rest, st, ret⟩ =
      ⟨newFrm h' (2 * k) (kids st.dict (h' + 1) k a).1 (kids st.dict (h' + 1) k b).1 ::
        ⟨h' + 1, k, a, b, 1, (kids st.dict (h' + 1) k a).2, (kids st.dict (h' + 1) k b).2, l⟩ ::
          rest, st, ret⟩ := by
    simp [fstep, hc]
  rw [e]
  obtain ⟨xa, hxa⟩ := fo.a
  obtain ⟨xb, hxb⟩ := fo.b
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, f2, f3, f4, -, -, -⟩ := FR
  simp only at f0 f1 f2 f3 f4
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold inner38
  refine MemSpec.bind (kidsSave_spec (h := h' + 1) (k := k) (dst := W + 6) (off := 5) lay' R.dict
    C.wf (kids_pre_of_rep hxa) c3 T3 (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro c1' m1 ⟨a1, a2, R1, hc1, fr1⟩
  refine MemSpec.bind (kidsSave_spec (h := h' + 1) (k := k) (dst := W + 7) (off := 6) lay' R1
    C.wf (kids_pre_of_rep hxb) (by hrd [fr1]) (by hrd [fr1]) (by omega) (by omega) (by omega)
    (by omega) (by omega)) ?_
  rintro c2' m2 ⟨b1, b2, R2, hc2, fr2⟩
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 1) (by hread) (by hrd [fr2, fr1])
  mstep subConstCell_spec (a := h' + 1) (by hrd [fr2, fr1])
  mstep wordOpCells_spec (a := BitVec.ofNat w k) (b := BitVec.ofNat w k) (by hrd [fr2, fr1])
    (by hrd [fr2, fr1]) eval_add_nat
  refine MemSpec.mono (push38_spec (p := S + 8 * (rest.length + 1)) (d := rest.length + 1)
    (h := h') (k := k + k) (a := (kids st.dict (h' + 1) k a).1)
    (b := (kids st.dict (h' + 1) k b).1)
    (by omega) (by omega) (by omega) (by hrd [fr2, fr1]) (by hrd [fr2, fr1]) (by hrd [fr2, fr1])
    (by hrd [fr2, fr1]) (by hrd [fr2, fr1]) (by hrd [fr2, fr1])) ?_
  rintro c m' ⟨rfl, dC', pC', FN, same⟩
  have e2 : k + k = 2 * k := by ring
  rw [e2] at FN
  refine ⟨cD, cC, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, le_rfl, by omega, ?_, by omega⟩
  · refine R2.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    simp (disch := omega) only [same, cellUpdate_other]
  · simpa using dC'
  · simp only [List.length_cons]
    rw [show S + 8 * (rest.length + 1 + 1) = S + 8 * (rest.length + 1) + 8 by ring]
    exact pC'
  · hrd [same, fr2, fr1]
  · refine ⟨by simpa using FN, ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun h ↦ ?_⟩, ?_⟩
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · hrd [same, fr2, fr1]
    · simp at h
    · refine SR.congr (by omega) fun i fi li ui ↦ ?_
      simp (disch := omega) only [same, cellUpdate_other, fr2, fr1]
  · intro i fi hi
    unfold WrT at hi
    simp (disch := omega) only [same, cellUpdate_other, fr2, fr1]

set_option maxHeartbeats 8000000 in

public theorem phase0_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p0 : f.ph = 0)
    (T3 : Holds m (W + 3) (S + 8 * rest.length)) (capC : cC + 8 * L.b ≤ L.capC) :
    MemSpec (phase0 W L) m (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC 0 (8 * L.b)
      (S + 8 * rest.length) (696 * L.b + 280)) := by
  obtain ⟨fo, dep⟩ := top_facts C
  have hk := frame_range lay R.dict fo
  have hk' := hk
  obtain ⟨r1, r2, r3, r4⟩ := hk'
  simp only at r1 r2 r3 r4
  have okk := lay.ok
  have pf := pow_fit okk
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  have FR := R.stk.1
  have SR := R.stk.2
  have f0 := FR.h
  have f1 := FR.k
  have f2 := FR.a
  have f3 := FR.b
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC dep
  unfold phase0
  mstep derefWordCell_spec (v := BitVec.ofNat w f.h) T3 (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w f.k) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w f.a) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w f.b) (by hread) (by hread)
  refine MemSpec.bind (orCacheLook38_spec okk (R.dict.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]) (by omega) hk
    (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c1 m3 ⟨cC3, fl, vl, R3, lo, hi, hit, low, keep, hc1⟩
  have o3 := cache_only (T := S + 8 * rest.length) lay' (by omega) low keep
  have lw : ∀ i, i < 2 ^ w → i < L.Cc + 5 → m3 (BitVec.ofNat w i) = _ :=
    fun i fi hi ↦ low i fi (Nat.zero_le _) hi
  have M3 : MRep L W S m3 ⟨f :: rest, st, ret⟩ cD cC3 :=
    { dict := R3
      depth := by simp only [List.length_cons]; hrd [lw]
      ptr := by simp only [List.length_cons]; hrd [lw]
      ret := by hrd [lw]
      stk := R.stk.congr (by simp only [List.length_cons]; omega) fun i fi li ui ↦ by
        simp only [List.length_cons] at ui
        simp (disch := omega) only [lw, cellUpdate_other] }
  have t3 : Holds m3 (W + 3) (S + 8 * rest.length) := by hrd [lw]
  have k1 : Holds m3 L.Cc f.h := by hrd [lw]
  have k2 : Holds m3 (L.Cc + 1) f.k := by hrd [lw]
  have k3 : Holds m3 (L.Cc + 2) f.a := by hrd [lw]
  have k4 : Holds m3 (L.Cc + 3) f.b := by hrd [lw]
  have o0 : Only (WrT L W S (S + 8 * rest.length)) m m3 := by
    refine Only.trans ?_ o3
    refine Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
      first | (unfold WrT; omega) | omega
  cases hcl : cLook f.h f.k f.a f.b st.cache with
  | some u =>
    have e3 : cC3 = cC := hit (by simp [hcl])
    subst e3
    simp only [hcl, Option.isSome_some, ite_true, Option.getD_some] at fl vl
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) fl
      (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    refine MemSpec.mono (hit38_spec lay' M3 C p0 hcl vl) ?_
    intro c m' hp
    exact StepPost.pre o0 le_rfl (by omega) le_rfl (by omega) hp (by omega)
  | none =>
    simp only [hcl, Option.isSome_none, Bool.false_eq_true, ite_false] at fl
    refine MemSpec.iteCell_zero fl ?_ (by omega)
    by_cases h0 : f.h = 0
    · refine MemSpec.iteCell_zero (by rw [h0] at k1; exact k1) ?_ (by omega)
      refine MemSpec.mono (leaf38_spec lay' M3 C p0 h0 hcl (by omega) k1 k2 k3 k4) ?_
      intro c m' hp
      exact StepPost.pre o0 le_rfl (by omega) lo (by omega) hp (by omega)
    · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w f.h) k1
        (ofNat_word_ne_zero (Nat.pos_of_ne_zero h0) (by omega)) ?_ (by omega)
      refine MemSpec.mono (inner38_spec lay' M3 C p0 h0 hcl t3 k1 k2 k3 k4) ?_
      intro c m' hp
      exact StepPost.pre o0 le_rfl (by omega) lo (by omega) hp (by omega)

end Phase0

section Phase2
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

set_option maxHeartbeats 8000000 in

public theorem phase2_spec (lay : OrLay38 w L W S H) {m : Mem w} {f : Frm} {rest : List Frm}
    {st : PState} {ret cD cC : ℕ} (R : MRep L W S m ⟨f :: rest, st, ret⟩ cD cC)
    (C : CfgOK H ⟨f :: rest, st, ret⟩) (p2 : f.ph = 2)
    (T3 : Holds m (W + 3) (S + 8 * rest.length)) (capD : cD + 4 * L.b ≤ L.capD)
    (capC : cC + 4 * L.b ≤ L.capC) (capI : st.fresh + 1 < L.capI) :
    MemSpec (phase2 W L) m (StepPost L W S m (fstep ⟨f :: rest, st, ret⟩) cD cC (4 * L.b)
      (4 * L.b) (S + 8 * rest.length) (696 * L.b + 280)) := by
  obtain ⟨fo, dep⟩ := top_facts C
  have hk := frame_range lay R.dict fo
  have hr := C.ret
  obtain ⟨h, k, a, b, ph, ar, br, l⟩ := f
  simp only [RetOK] at p2 dep hk hr
  subst p2
  obtain ⟨h1, -, -⟩ := fo.kid (by simp)
  simp only at h1
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have e : fstep ⟨⟨h' + 1, k, a, b, 2, ar, br, l⟩ :: rest, st, ret⟩ =
      ⟨rest, addCache (h' + 1) k a b (internPair (h' + 1) k l ret st).1
        (internPair (h' + 1) k l ret st).2, (internPair (h' + 1) k l ret st).1⟩ := by
    simp [fstep]
  rw [e]
  obtain ⟨x, hx⟩ := fo.left rfl
  obtain ⟨y, hy⟩ := hr.2 rfl
  simp only [Nat.add_sub_cancel] at hx hy
  obtain ⟨-, -, -, prep, -⟩ := internPair_spec C.wf hx hy
  have okk := lay.ok
  have pf := pow_fit okk
  have lay' := lay
  have hl : l < 2 ^ L.b := repOK_lt okk R.dict ⟨x, hx⟩
  have hrt : ret < 2 ^ L.b := repOK_lt okk R.dict ⟨y, hy⟩
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, f2, f3, -, -, -, f7⟩ := FR
  have f7 := f7 rfl
  simp only at f0 f1 f2 f3 f7
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold phase2
  mstep derefWordCell_spec (v := BitVec.ofNat w (h' + 1)) T3 (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w l) (by hread) (by hread)
  mstep copyWordCell_spec (v := BitVec.ofNat w ret) (by hread)
  refine MemSpec.bind (internPair38_spec (h := h' + 1) (k := k) (l := l) (r := ret) okk
    (R.dict.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other])
    ⟨hk.1, hk.2.1, hl, hrt⟩ capD capI (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c1 m2 ⟨cD', oC, R2, lo, hi, s1, s2, s3, -, s5, hc1⟩
  have oi := intern_only (T := S + 8 * rest.length) lay' (by omega) capI s1 s2 s3 s5
  have sl : ∀ i, i < 2 ^ w → i < L.X → m2 (BitVec.ofNat w i) = _ :=
    fun i fi hi ↦ s1 i fi (Nat.zero_le _) hi
  have hu : (internPair (h' + 1) k l ret st).1 < 2 ^ w := by
    have := repOK_lt okk R2 ⟨_, prep⟩
    simp only at this
    omega
  mstep derefWordCell_spec (v := BitVec.ofNat w (h' + 1)) (by hrd [sl]) (by hrd [sl])
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hrd [sl]) (by hrd [sl])
  mstep derefWordCell_spec (v := BitVec.ofNat w a) (by hrd [sl]) (by hrd [sl])
  mstep derefWordCell_spec (v := BitVec.ofNat w b) (by hrd [sl]) (by hrd [sl])
  mstep copyWordCell_spec (by hread)
  refine MemSpec.bind (orCacheAdd38_spec (u := (internPair (h' + 1) k l ret st).1) okk
    (R2.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other])
    (by omega) hk hu (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c2 m4 ⟨cC', R4, lo', hi', -, low, keep, hc2⟩
  have oc := cache_only (T := S + 8 * rest.length) lay' (by omega) low keep
  have lw : ∀ i, i < 2 ^ w → i < L.Cc + 5 → m4 (BitVec.ofNat w i) = _ :=
    fun i fi hi ↦ low i fi (Nat.zero_le _) hi
  have u4 : Holds m4 (L.Cc + 4) (internPair (h' + 1) k l ret st).1 := by hrd [lw]
  have d4 : Holds m4 W (rest.length + 1) := by hrd [lw, sl]
  have p4 : Holds m4 (W + 1) (S + 8 * (rest.length + 1)) := by hrd [lw, sl]
  mstep copyWordCell_spec u4
  refine MemSpec.mono (pop38_spec (p := S + 8 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD', cC', ⟨?_, ?_, ?_, ?_, ?_⟩, lo, by omega, lo', by omega, ?_, by omega⟩
  · refine R4.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    simp (disch := omega) only [same, cellUpdate_other]
  · simpa using dC'
  · rw [show S + 8 * rest.length = S + 8 * (rest.length + 1) - 8 by omega]; exact pC'
  · hrd [same]
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    simp (disch := omega) only [same, cellUpdate_other, lw, sl]
  · refine Only.trans ?_ (oi.trans (Only.trans ?_ (oc.trans ?_)))
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
        first | (unfold WrT; omega) | omega
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_)
        ?_ ?_) ?_ ?_ <;> first | (unfold WrT; omega) | omega
    · intro i fi hi
      unfold WrT at hi
      simp (disch := omega) only [same, cellUpdate_other]

end Phase2

@[expose] public def BodyPost {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : Cfg)
    (cD cC : ℕ) : ℕ → Mem w → Prop := fun c m' ↦ ∃ cD' cC',
  MRep L W S m' g cD' cC' ∧ cD ≤ cD' ∧ cD' ≤ cD + 4 * L.b ∧ cC ≤ cC' ∧ cC' ≤ cC + 8 * L.b ∧
    Only (Wr38 L W) m m' ∧ c + 4 ≤ 700 * L.b + 320

section Body
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

theorem StepPost.body {m₀ m m' : Mem w} {g : Cfg} {cD cC dD dC T B c c' : ℕ}
    (lay : OrLay38 w L W S H) (hT : W ≤ T) (o : Only (WrT L W S T) m₀ m)
    (h : StepPost L W S m g cD cC dD dC T B c m') (hD : dD ≤ 4 * L.b) (hC : dC ≤ 8 * L.b)
    (hB : c ≤ B → c' + 4 ≤ 700 * L.b + 320) : BodyPost L W S m₀ g cD cC c' m' := by
  obtain ⟨cD', cC', R, h1, h2, h3, h4, o', hc⟩ := h
  have := lay.sk
  exact ⟨cD', cC', R, h1, by omega, h3, by omega,
    (o.trans o').mono fun i hi ↦ wrT_wr (by omega) hT hi, hB hc⟩

set_option maxHeartbeats 4000000 in

public theorem body38_spec (lay : OrLay38 w L W S H) {m : Mem w} {g : Cfg} {cD cC : ℕ}
    (R : MRep L W S m g cD cC) (C : CfgOK H g) (ne : g.stk ≠ [])
    (capD : cD + 4 * L.b ≤ L.capD) (capC : cC + 8 * L.b ≤ L.capC)
    (capI : g.st.fresh + 1 < L.capI) :
    MemSpec (body38 W L) m (BodyPost L W S m (fstep g) cD cC) := by
  obtain ⟨stk, st, ret⟩ := g
  cases stk with
  | nil => exact absurd rfl ne
  | cons f rest =>
  obtain ⟨fo, dep⟩ := top_facts C
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  have fph := fo.ph
  have f4 := R.stk.1.ph
  have pC := R.ptr
  simp only [List.length_cons] at pC
  simp only at capI
  unfold body38
  mstep subConstCell_spec pC
  have T3 : Holds (cellUpdate m (W + 3) (.word (BitVec.ofNat w (S + 8 * (rest.length + 1) - 8))))
      (W + 3) (S + 8 * rest.length) := by
    rw [show S + 8 * rest.length = S + 8 * (rest.length + 1) - 8 by omega]; hread
  mstep derefWordCell_spec (v := BitVec.ofNat w f.ph) T3 (by hread)
  have M1 : MRep L W S (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 8 * (rest.length + 1) - 8)))) (W + 8)
      (.word (BitVec.ofNat w f.ph))) ⟨f :: rest, st, ret⟩ cD cC :=
    { dict := R.dict.congr okk fun i fi ho ↦ by
        unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]
      depth := by have := R.depth; hread
      ptr := by have := R.ptr; hread
      ret := by have := R.ret; hread
      stk := R.stk.congr (by simp only [List.length_cons]; omega) fun i fi li ui ↦ by
        simp only [List.length_cons] at ui
        simp (disch := omega) only [cellUpdate_other] }
  have t3 : Holds (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 8 * (rest.length + 1) - 8)))) (W + 8)
      (.word (BitVec.ofNat w f.ph))) (W + 3) (S + 8 * rest.length) := by hread
  have o0 : Only (WrT L W S (S + 8 * rest.length)) m (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 8 * (rest.length + 1) - 8)))) (W + 8)
      (.word (BitVec.ofNat w f.ph))) := by
    refine Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_ <;> first | (unfold WrT; omega) | omega
  by_cases p0 : f.ph = 0
  · refine MemSpec.iteCell_zero (by rw [p0]; hread) ?_ (by omega)
    refine MemSpec.mono (phase0_spec lay' M1 C p0 t3 capC) ?_
    intro c m' hp
    exact hp.body lay' (by omega) o0 (by omega) le_rfl (by omega)
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w f.ph) (by hread)
      (ofNat_word_ne_zero (Nat.pos_of_ne_zero p0) (by omega)) ?_ (by omega)
    mstep subConstCell_spec (a := f.ph) (by hread)
    have M2 : MRep L W S (cellUpdate (cellUpdate (cellUpdate m (W + 3)
        (.word (BitVec.ofNat w (S + 8 * (rest.length + 1) - 8)))) (W + 8)
        (.word (BitVec.ofNat w f.ph))) (W + 8) (.word (BitVec.ofNat w (f.ph - 1))))
        ⟨f :: rest, st, ret⟩ cD cC :=
      { dict := M1.dict.congr okk fun i fi ho ↦ by
          unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]
        depth := by have := R.depth; simp only at this; hread
        ptr := by have := R.ptr; simp only at this; hread
        ret := by have := R.ret; simp only at this; hread
        stk := M1.stk.congr (by simp only [List.length_cons]; omega) fun i fi li ui ↦ by
          simp only [List.length_cons] at ui
          simp (disch := omega) only [cellUpdate_other] }
    have o0' := Only.upd (v := .word (BitVec.ofNat w (f.ph - 1))) o0
      (by unfold WrT; omega) (by omega : W + 8 < 2 ^ w)
    by_cases p1 : f.ph = 1
    · refine MemSpec.iteCell_zero (by rw [p1]; hread) ?_ (by omega)
      refine MemSpec.mono (phase1_spec lay' M2 C p1 (by hread)) ?_
      intro c m' hp
      exact hp.body lay' (by omega) o0' (by omega) (by omega) (by omega)
    · have p2 : f.ph = 2 := by omega
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w (f.ph - 1)) (by hread)
        (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      refine MemSpec.mono (phase2_spec lay' M2 C p2 (by hread) (by omega) (by omega) capI) ?_
      intro c m' hp
      exact hp.body lay' (by omega) o0' le_rfl (by omega) (by omega)

end Body

section Loop
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

theorem iterate_nil (n : ℕ) (st : PState) (ret : ℕ) :
    fstep^[n] ⟨[], st, ret⟩ = ⟨[], st, ret⟩ :=
  Function.iterate_fixed (fstep_nil st ret) n

@[expose] public def LoopInv {w : ℕ} (L : DictLayout38) (W S H : ℕ) (m₀ : Mem w) (gfin : Cfg)
    (N cD₀ cC₀ fr₀ : ℕ) (q : Cfg × ℕ) (m : Mem w) : Prop :=
  ∃ cD cC, MRep L W S m q.1 cD cC ∧ CfgOK H q.1 ∧ fstep^[q.2] q.1 = gfin ∧ q.2 ≤ N ∧
    cD₀ ≤ cD ∧ cD + 4 * L.b * q.2 ≤ cD₀ + 4 * L.b * N ∧ cC₀ ≤ cC ∧
    cC + 8 * L.b * q.2 ≤ cC₀ + 8 * L.b * N ∧ q.1.st.fresh + q.2 ≤ fr₀ + N ∧ Only (Wr38 L W) m₀ m

theorem cfg_depth {g : Cfg} (C : CfgOK H g) : g.stk.length ≤ H + 1 := by
  obtain ⟨stk, st, ret⟩ := g
  cases stk with
  | nil => simp
  | cons f rest =>
    have := (top_facts C).2
    simp only [List.length_cons]
    omega

set_option maxHeartbeats 1000000 in

public theorem loop38_spec (lay : OrLay38 w L W S H) {m : Mem w} {g₀ gfin : Cfg} {N cD cC : ℕ}
    (R : MRep L W S m g₀ cD cC) (C : CfgOK H g₀) (run : fstep^[N] g₀ = gfin) (fin : gfin.stk = [])
    (capD : cD + 4 * L.b * N ≤ L.capD) (capC : cC + 8 * L.b * N ≤ L.capC)
    (capI : g₀.st.fresh + N < L.capI) :
    MemSpec (whileCell W (body38 W L)) m fun c m' ↦ ∃ cD' cC',
      MRep L W S m' gfin cD' cC' ∧ cD ≤ cD' ∧ cD' ≤ cD + 4 * L.b * N ∧ cC ≤ cC' ∧
      cC' ≤ cC + 8 * L.b * N ∧ Only (Wr38 L W) m m' ∧ c ≤ (700 * L.b + 320) * N + 3 := by
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb⟩ := lay
  have bH : H + 1 < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b); omega
  refine MemSpec.mono (MemSpec.whileCell (G := Cfg × ℕ)
    (LoopInv L W S H m gfin N cD cC g₀.st.fresh) (fun q ↦ q.2)
    (fun q ↦ (700 * L.b + 320) * q.2) (by omega) ?_ ?_ (g := (g₀, N))
    ⟨cD, cC, R, C, run, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Only.refl _ _⟩) ?_
  · rintro q m' ⟨_, _, R', -⟩
    exact ⟨_, R'.depth⟩
  · rintro ⟨g, n⟩ m' v ⟨cD', cC', R', C', run', hn, h1, h2, h3, h4, h5, o⟩ hv hz
    simp only at run' hn h2 h4 h5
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
    have e1 : 4 * L.b * (n' + 1) = 4 * L.b * n' + 4 * L.b := by ring
    have e2 : 8 * L.b * (n' + 1) = 8 * L.b * n' + 8 * L.b := by ring
    have e3 : (700 * L.b + 320) * (n' + 1) = (700 * L.b + 320) * n' + (700 * L.b + 320) := by
      ring
    have e4 : 4 * L.b * n' ≤ 4 * L.b * N := Nat.mul_le_mul_left _ (by omega)
    have e5 : 8 * L.b * n' ≤ 8 * L.b * N := Nat.mul_le_mul_left _ (by omega)
    have e6 : 4 * L.b * N ≤ 4 * L.b * N := le_rfl
    rw [e1] at h2
    rw [e2] at h4
    refine MemSpec.mono (body38_spec lay' R' C' ne (by omega) (by omega) (by simp only; omega)) ?_
    rintro c m'' ⟨cD'', cC'', R'', g1, g2, g3, g4, o', hc⟩
    have fr := fstep_fresh g
    refine ⟨(fstep g, n'), ⟨cD'', cC'', R'', cfgOK_fstep C', ?_, by simp only; omega,
      by omega, ?_, by omega, ?_, ?_, o.trans o'⟩, by simp only; omega, ?_⟩
    · simp only; rw [← Function.iterate_succ_apply]; exact run'
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; rw [e3]; omega
  · rintro c m' ⟨⟨g, n⟩, ⟨cD', cC', R', C', run', hn, h1, h2, h3, h4, h5, o⟩, hz, hc⟩
    simp only at run' hn h2 h4 hc
    have ge : g = gfin := by
      obtain ⟨stk, st, ret⟩ := g
      cases stk with
      | nil => rw [iterate_nil] at run'; exact run'
      | cons f rest =>
        exfalso
        have d := R'.depth
        have dl := cfg_depth C'
        simp only [List.length_cons] at d dl
        rw [d] at hz
        exact ofNat_word_ne_zero (Nat.succ_pos _) (by omega) (Value.word.inj (Option.some.inj hz))
    subst ge
    have e4 : 4 * L.b * n ≥ 0 := Nat.zero_le _
    have e7 : (700 * L.b + 320) * n ≤ (700 * L.b + 320) * N := Nat.mul_le_mul_left _ hn
    exact ⟨cD', cC', R', h1, by omega, h3, by omega, o, by omega⟩

end Loop

section Main
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

set_option maxHeartbeats 2000000 in

public theorem orRec38_spec (lay : OrLay38 w L W S H) {m : Mem w} {P : List Call} {st : PState}
    {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (good : Good P st) {h k a b : ℕ}
    (hn : h ≤ H ∧ k < 2 ^ (H - h)) {x y : List Bool} (ha : Rep st.dict h k a x)
    (hb : Rep st.dict h k b y)
    (capD : cD + 12 * L.b * (orRec h k a b st).cnt ≤ L.capD)
    (capC : cC + 24 * L.b * (orRec h k a b st).cnt ≤ L.capC)
    (capI : st.fresh + 3 * (orRec h k a b st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) b) :
    MemSpec (orRec38 L W S) m fun c m' ↦ ∃ cD' cC',
      Holds m' (W + 2) (orRec h k a b st).out ∧ DictRep38 L m' (orRec h k a b st).st cD' cC' ∧
      cD ≤ cD' ∧ cD' ≤ cD + 12 * L.b * (orRec h k a b st).cnt ∧ cC ≤ cC' ∧
      cC' ≤ cC + 24 * L.b * (orRec h k a b st).cnt ∧ Only (Wr38 L W) m m' ∧
      c ≤ (2100 * L.b + 960) * (orRec h k a b st).cnt + 62 := by
  obtain ⟨N, hN, run⟩ := fstep_run h k a b st [] 0
  set cnt := (orRec h k a b st).cnt with hcnt
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb'⟩ := lay
  have e1 : 4 * L.b * N ≤ 12 * L.b * cnt := by
    have := Nat.mul_le_mul_left (4 * L.b) hN; rw [show 4 * L.b * (3 * cnt) = 12 * L.b * cnt by ring]
      at this; exact this
  have e2 : 8 * L.b * N ≤ 24 * L.b * cnt := by
    have := Nat.mul_le_mul_left (8 * L.b) hN; rw [show 8 * L.b * (3 * cnt) = 24 * L.b * cnt by ring]
      at this; exact this
  have e3 : (700 * L.b + 320) * N ≤ (2100 * L.b + 960) * cnt := by
    have := Nat.mul_le_mul_left (700 * L.b + 320) hN
    rw [show (700 * L.b + 320) * (3 * cnt) = (2100 * L.b + 960) * cnt by ring] at this; exact this
  unfold orRec38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec (k := S)
  refine MemSpec.bind (push38_spec (p := S) (d := 0) (h := h) (k := k) (a := a) (b := b)
    (by omega) (by omega) (by omega) (by hread) (by hread) (by hread) (by hread) (by hread)
    (by hread)) ?_
  rintro c1 m1 ⟨rfl, dC, pC, FN, same⟩
  have M1 : MRep L W S m1 ⟨[newFrm h k a b], st, 0⟩ cD cC :=
    { dict := rep.congr okk fun i fi ho ↦ by
        unfold Owned38 at ho; simp (disch := omega) only [same, cellUpdate_other]
      depth := by simpa using dC
      ptr := by simpa using pC
      ret := by hrd [same]
      stk := ⟨by simpa using FN, trivial⟩ }
  have C1 : CfgOK H ⟨[newFrm h k a b], st, 0⟩ :=
    { wf := good.wf
      cache := fun c hc ↦ let ⟨_, _, _, _, h3⟩ := good.disc c hc; ⟨_, h3⟩
      frames := fun f hf ↦ by
        simp only [List.mem_singleton] at hf
        subst hf
        exact ⟨hn, ⟨x, ha⟩, ⟨y, hb⟩, by simp [newFrm], fun h ↦ absurd rfl h,
          fun h ↦ absurd h (by simp [newFrm])⟩
      chain := trivial
      ret := ⟨fun h ↦ absurd h (by simp [newFrm]), fun h ↦ absurd h (by simp [newFrm])⟩ }
  refine MemSpec.mono (loop38_spec lay' M1 C1 run rfl (by omega) (by omega) (by simp only; omega))
    ?_
  rintro c m' ⟨cD', cC', R', h1, h2, h3, h4, o, hc⟩
  refine ⟨cD', cC', R'.ret, R'.dict, h1, by omega, h3, by omega, Only.trans ?_ o, by omega⟩
  intro i fi hi
  unfold Wr38 at hi
  simp (disch := omega) only [same, cellUpdate_other]

public theorem orRec38_realFree (L : DictLayout38) (W S : ℕ) : (orRec38 L W S).RealFree = true :=
  rfl

public theorem orRec38_safe (U : Catalogue w) (lay : OrLay38 w L W S H) {m : Mem w}
    {P : List Call} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (good : Good P st)
    {h k a b : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h)) {x y : List Bool} (ha : Rep st.dict h k a x)
    (hb : Rep st.dict h k b y)
    (capD : cD + 12 * L.b * (orRec h k a b st).cnt ≤ L.capD)
    (capC : cC + 24 * L.b * (orRec h k a b st).cnt ≤ L.capC)
    (capI : st.fresh + 3 * (orRec h k a b st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) b) : SafeAtG U (orRec38 L W S) m :=
  SafeAtG.of_realFree_memSpec (orRec38_realFree L W S)
    (orRec38_spec lay rep good hn ha hb capD capC capI c4 c5 c6 c7)

end Main

@[expose] public def orDemoL : DictLayout38 :=
  { b := 4, X := 25, Cd := 33, Cc := 50, Bd := 67, capD := 200, Bc := 867, capC := 300,
    inv := 2067, capI := 16 }

public theorem orDemoL_lay {w : ℕ} (hw : 12 ≤ w) : OrLay38 w orDemoL 0 9 1 := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  exact ⟨⟨by simp [orDemoL], by simp [orDemoL], by simp [orDemoL], by simp [orDemoL],
    by simp [orDemoL], by simp [orDemoL]; omega, by simp [orDemoL]; omega, by simp [orDemoL]⟩,
    by omega, by simp [orDemoL], by simp [orDemoL]⟩

@[expose] public def orDemoFin : PState :=
  ⟨[⟨1, 0, 1, 0, 1⟩], [⟨1, 0, 1, 0, 1⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1⟩], 2⟩

public theorem demo_or : orRec 1 0 1 0 demoSt1 = ⟨1, orDemoFin, 3⟩ := rfl

@[expose] public def orDemo : Stmt :=
  .seq (dictInit38 orDemoL)
  (.seq (storeConstCell 1 33)
  (.seq (storeConstCell 0 34)
  (.seq (storeConstCell 1 35)
  (.seq (storeConstCell 0 36)
  (.seq (internPair38 orDemoL)
  (.seq (storeConstCell 1 4)
  (.seq (storeConstCell 0 5)
  (.seq (copyWordCell 39 6)
  (.seq (storeConstCell 0 7) (orRec38 orDemoL 0 9))))))))))

local macro "dn" : tactic => `(tactic| first
  | omega
  | (simp [orDemoL, PState.empty, demoSt1, InRange] <;> omega)
  | simp [orDemoL, PState.empty, demoSt1, InRange])

set_option maxHeartbeats 2000000 in

public theorem orDemo_spec {w : ℕ} (hw : 12 ≤ w) (m : Mem w) :
    MemSpec orDemo m fun _ m' ↦ Holds m' 2 1 ∧ ∃ cD cC, DictRep38 orDemoL m' orDemoFin cD cC := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  have lay := orDemoL_lay hw
  have ok := lay.ok
  unfold orDemo
  refine MemSpec.bind (dictInit38_spec ok (by dn) (by dn) (by dn)) ?_
  rintro c0 m0 ⟨R0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (internPair38_spec (h := 1) (k := 0) (l := 1) (r := 0) ok
    (R0.congr ok fun i fi ho ↦ by
      simp only [Owned38, orDemoL] at ho
      rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other])
    (by dn) (by dn) (by dn) (by show Holds _ 33 1; hread) (by show Holds _ 34 0; hread)
    (by show Holds _ 35 1; hread) (by show Holds _ 36 0; hread)) ?_
  rintro c1 m1 ⟨cD1, o1, R1, -, hi1, -, -, -, -, -, -⟩
  rw [demo_intern1] at o1 R1
  have hi1' : cD1 ≤ 17 := by simpa [orDemoL] using hi1
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (v := BitVec.ofNat w 1) (by hread)
  mstep storeConstCell_spec
  have good : Good ([] : List Call) demoSt1 :=
    ⟨demo_wf, by simp [demoSt1], by simp [Disc, demoSt1]⟩
  have ha : Rep demoSt1.dict 1 0 1 ([true] ++ [false]) :=
    .node 0 0 ⟨1, 0, 1, 0, 1⟩ [true] [false] (by simp [demoSt1]) rfl rfl (.leaf1 _) (.leaf0 _)
  refine MemSpec.mono (orRec38_spec (P := []) lay (R1.congr ok fun i fi ho ↦ by
      simp only [Owned38, orDemoL] at ho
      rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other])
    good (h := 1) (k := 0) (a := 1) (b := 0) (by decide) ha (rep_zero _ 1 0)
    (by rw [demo_or]; simp only [orDemoL]; omega) (by rw [demo_or]; simp only [orDemoL]; omega)
    (by rw [demo_or]; simp only [orDemoL, demoSt1]; omega)
    (by show Holds _ 4 1; hread) (by show Holds _ 5 0; hread) (by show Holds _ 6 1; hread)
    (by show Holds _ 7 0; hread)) ?_
  rintro c m' ⟨cD', cC', out, R', -⟩
  rw [demo_or] at out R'
  exact ⟨out, cD', cC', R'⟩

#print axioms fstep_run
#print axioms cfgOK_fstep
#print axioms phase0_spec
#print axioms phase1_spec
#print axioms phase2_spec
#print axioms body38_spec
#print axioms loop38_spec
#print axioms orRec38_spec
#print axioms orRec38_safe
#print axioms orDemo_spec

end BeyondImp038OrMachine
