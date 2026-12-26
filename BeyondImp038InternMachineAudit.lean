module

public import BeyondImp038OrMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038InternMachine
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
open BeyondImp038OrMachine

@[expose] public def gAt (chg : List ℕ) (j : ℕ) : ℕ := chg.getD j 0

@[expose] public def scanF (chg : List ℕ) (bd : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | n + 1, j => if gAt chg j < bd then scanF chg bd n (j + 1) else j

theorem scanF_ge (chg : List ℕ) (bd : ℕ) : ∀ n j, j ≤ scanF chg bd n j
  | 0, j => le_rfl
  | n + 1, j => by
    simp only [scanF]
    split_ifs
    · exact le_trans (Nat.le_succ j) (scanF_ge chg bd n (j + 1))
    · exact le_rfl

theorem scanF_le (chg : List ℕ) (bd : ℕ) : ∀ n j, scanF chg bd n j ≤ j + n
  | 0, j => le_rfl
  | n + 1, j => by
    simp only [scanF]
    split_ifs
    · have := scanF_le chg bd n (j + 1); omega
    · omega

theorem scanF_lt (chg : List ℕ) (bd : ℕ) : ∀ n j i, j ≤ i → i < scanF chg bd n j → gAt chg i < bd
  | 0, j, i, h1, h2 => by simp only [scanF] at h2; omega
  | n + 1, j, i, h1, h2 => by
    simp only [scanF] at h2
    split_ifs at h2 with hc
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hc
      · exact scanF_lt chg bd n (j + 1) i h1 h2
    · omega

theorem scanF_stop (chg : List ℕ) (bd : ℕ) : ∀ n j, scanF chg bd n j < j + n →
    bd ≤ gAt chg (scanF chg bd n j)
  | 0, j, h => by simp only [scanF] at h; omega
  | n + 1, j, h => by
    simp only [scanF] at h ⊢
    split_ifs at h ⊢ with hc
    · exact scanF_stop chg bd n (j + 1) (by omega)
    · omega

theorem scanF_step {chg : List ℕ} {bd j hi : ℕ} (h1 : j < hi) (h2 : gAt chg j < bd) :
    scanF chg bd (hi - j) j = scanF chg bd (hi - (j + 1)) (j + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, hi - j = n + 1 := ⟨hi - j - 1, by omega⟩
  rw [hn, show hi - (j + 1) = n by omega]
  simp only [scanF, h2, ite_true]

theorem scanF_done {chg : List ℕ} {bd j hi : ℕ} (h : ¬ (j < hi ∧ gAt chg j < bd)) :
    scanF chg bd (hi - j) j = j := by
  rcases Nat.eq_zero_or_pos (hi - j) with h0 | h0
  · rw [h0]; rfl
  · obtain ⟨n, hn⟩ : ∃ n, hi - j = n + 1 := ⟨hi - j - 1, by omega⟩
    rw [hn]
    simp only [scanF]
    have : ¬ gAt chg j < bd := fun h' ↦ h ⟨by omega, h'⟩
    simp [this]

@[expose] public def RangeOK (chg : List ℕ) (h k lo hi : ℕ) : Prop :=
  lo ≤ hi ∧ hi ≤ chg.length ∧ ∀ j < chg.length, (lo ≤ j ∧ j < hi ↔ inBlk h k (gAt chg j) = true)

public theorem gAt_eq {chg : List ℕ} {j : ℕ} (h : j < chg.length) : gAt chg j = chg[j] := by
  simp [gAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem gAt_mono {chg : List ℕ} (hs : chg.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < chg.length) : gAt chg i ≤ gAt chg j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [gAt_eq (by omega), gAt_eq hj]
    exact List.pairwise_iff_getElem.1 hs i j (by omega) hj hlt

public theorem any_iff_range {chg : List ℕ} {h k lo hi : ℕ} (R : RangeOK chg h k lo hi) :
    chg.any (inBlk h k) = true ↔ lo < hi := by
  obtain ⟨r1, r2, r3⟩ := R
  constructor
  · intro hany
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.1 hany
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := (r3 j hj).2 (by rw [gAt_eq hj]; exact hb)
    omega
  · intro hlt
    have hl : lo < chg.length := by omega
    refine List.any_eq_true.2 ⟨chg[lo], List.getElem_mem hl, ?_⟩
    rw [← gAt_eq hl]
    exact (r3 lo hl).1 ⟨le_rfl, hlt⟩

theorem inBlk_left (h k x : ℕ) :
    inBlk h (2 * k) x = true ↔ inBlk (h + 1) k x = true ∧ x < (2 * k + 1) * 2 ^ h := by
  have e1 : k * (2 * 2 ^ h) = 2 * (k * 2 ^ h) := by ring
  have e2 : 2 * k * 2 ^ h = 2 * (k * 2 ^ h) := by ring
  have e3 : (2 * k + 1) * 2 ^ h = 2 * (k * 2 ^ h) + 2 ^ h := by ring
  have e4 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  simp only [inBlk, decide_eq_true_eq, e1, e2, e3, e4]
  generalize k * 2 ^ h = X
  generalize 2 ^ h = P
  omega

theorem inBlk_right (h k x : ℕ) :
    inBlk h (2 * k + 1) x = true ↔ inBlk (h + 1) k x = true ∧ (2 * k + 1) * 2 ^ h ≤ x := by
  have e1 : k * (2 * 2 ^ h) = 2 * (k * 2 ^ h) := by ring
  have e3 : (2 * k + 1) * 2 ^ h = 2 * (k * 2 ^ h) + 2 ^ h := by ring
  have e4 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  simp only [inBlk, decide_eq_true_eq, e1, e3, e4]
  generalize k * 2 ^ h = X
  generalize 2 ^ h = P
  omega

public theorem range_split {chg : List ℕ} (hs : chg.Pairwise (· ≤ ·)) {h k lo hi : ℕ}
    (R : RangeOK chg (h + 1) k lo hi) :
    RangeOK chg h (2 * k) lo (scanF chg ((2 * k + 1) * 2 ^ h) (hi - lo) lo) ∧
    RangeOK chg h (2 * k + 1) (scanF chg ((2 * k + 1) * 2 ^ h) (hi - lo) lo) hi := by
  obtain ⟨r1, r2, r3⟩ := R
  set bd := (2 * k + 1) * 2 ^ h
  set md := scanF chg bd (hi - lo) lo with hmd
  have m1 : lo ≤ md := scanF_ge _ _ _ _
  have m2 : md ≤ hi := by have := scanF_le chg bd (hi - lo) lo; omega
  have sl : ∀ i, lo ≤ i → i < md → gAt chg i < bd := scanF_lt chg bd (hi - lo) lo
  have ss : md < hi → bd ≤ gAt chg md := fun h ↦ scanF_stop chg bd (hi - lo) lo (by omega)
  refine ⟨⟨m1, by omega, fun j hj ↦ ?_⟩, ⟨m2, r2, fun j hj ↦ ?_⟩⟩
  · rw [inBlk_left]
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨(r3 j hj).1 ⟨a1, by omega⟩, sl j a1 a2⟩
    · rintro ⟨a1, a2⟩
      obtain ⟨b1, b2⟩ := (r3 j hj).2 a1
      refine ⟨b1, ?_⟩
      by_contra hc
      have := ss (by omega)
      have := gAt_mono hs (i := md) (j := j) (by omega) hj
      omega
  · rw [inBlk_right]
    constructor
    · rintro ⟨a1, a2⟩
      refine ⟨(r3 j hj).1 ⟨by omega, a2⟩, ?_⟩
      have := ss (by omega)
      have := gAt_mono hs (i := md) (j := j) a1 hj
      omega
    · rintro ⟨a1, a2⟩
      obtain ⟨b1, b2⟩ := (r3 j hj).2 a1
      refine ⟨?_, b2⟩
      by_contra hc
      have := sl j b1 (by omega)
      omega

public structure DFrm where
  h : ℕ
  k : ℕ
  a : ℕ
  lo : ℕ
  hi : ℕ
  ph : ℕ
  ar : ℕ
  md : ℕ
  l : ℕ

public structure DCfg where
  stk : List DFrm
  st : PState
  ret : ℕ
  sc : ℕ

@[expose] public def newD (h k a lo hi : ℕ) : DFrm := ⟨h, k, a, lo, hi, 0, 0, 0, 0⟩

@[expose] public def bdOf (h k : ℕ) : ℕ := (2 * k + 1) * 2 ^ (h - 1)

@[expose] public def dstep (v : ℕ → Bool) (chg : List ℕ) : DCfg → DCfg
  | ⟨[], st, ret, sc⟩ => ⟨[], st, ret, sc⟩
  | ⟨f :: rest, st, ret, sc⟩ =>
    if f.ph = 0 then
      if f.lo < f.hi then
        if f.h = 0 then ⟨rest, st, if v f.k then 1 else 0, sc⟩
        else
          ⟨newD (f.h - 1) (2 * f.k) (kids st.dict f.h f.k f.a).1 f.lo
              (scanF chg (bdOf f.h f.k) (f.hi - f.lo) f.lo) ::
            ⟨f.h, f.k, f.a, f.lo, f.hi, 1, (kids st.dict f.h f.k f.a).2,
              scanF chg (bdOf f.h f.k) (f.hi - f.lo) f.lo, f.l⟩ :: rest, st, ret,
            sc + (scanF chg (bdOf f.h f.k) (f.hi - f.lo) f.lo - f.lo)⟩
      else ⟨rest, st, f.a, sc⟩
    else if f.ph = 1 then
      ⟨newD (f.h - 1) (2 * f.k + 1) f.ar f.md f.hi ::
        ⟨f.h, f.k, f.a, f.lo, f.hi, 2, f.ar, f.md, ret⟩ :: rest, st, ret, sc⟩
    else
      ⟨rest, (internPair f.h f.k f.l ret st).2, (internPair f.h f.k f.l ret st).1, sc⟩

public theorem dstep_nil (v : ℕ → Bool) (chg : List ℕ) (st : PState) (ret sc : ℕ) :
    dstep v chg ⟨[], st, ret, sc⟩ = ⟨[], st, ret, sc⟩ := rfl

public theorem dstep_run (v : ℕ → Bool) (chg : List ℕ) (hs : chg.Pairwise (· ≤ ·)) (h : ℕ) :
    ∀ (k a lo hi : ℕ) (st : PState) (rest : List DFrm) (ret sc : ℕ), RangeOK chg h k lo hi →
    ∃ n s, n ≤ 3 * (internD v chg h k a st).cnt ∧ s ≤ h * (hi - lo) ∧
      (dstep v chg)^[n] ⟨newD h k a lo hi :: rest, st, ret, sc⟩ =
        ⟨rest, (internD v chg h k a st).st, (internD v chg h k a st).out, sc + s⟩ := by
  induction h with
  | zero =>
    intro k a lo hi st rest ret sc R
    have hR := any_iff_range R
    by_cases hlt : lo < hi
    · have hany : chg.any (inBlk 0 k) = true := hR.2 hlt
      refine ⟨1, 0, by simp [internD, hany], by omega, ?_⟩
      simp [internD, hany, dstep, newD, hlt]
    · have hany : chg.any (inBlk 0 k) = false := by
        cases e : chg.any (inBlk 0 k)
        · rfl
        · exact absurd (hR.1 e) hlt
      refine ⟨1, 0, by simp [internD, hany], by omega, ?_⟩
      simp [internD, hany, dstep, newD, hlt]
  | succ h ih =>
    intro k a lo hi st rest ret sc R
    have hR := any_iff_range R
    by_cases hlt : lo < hi
    · have hany : chg.any (inBlk (h + 1) k) = true := hR.2 hlt
      obtain ⟨R0, R1⟩ := range_split hs R
      set md := scanF chg ((2 * k + 1) * 2 ^ h) (hi - lo) lo with hmd
      have m1 : lo ≤ md := scanF_ge _ _ _ _
      have m2 : md ≤ hi := by have := scanF_le chg ((2 * k + 1) * 2 ^ h) (hi - lo) lo; omega
      set A := kids st.dict (h + 1) k a with hA
      obtain ⟨n0, s0, hn0, hs0, e0⟩ := ih (2 * k) A.1 lo md st
        (⟨h + 1, k, a, lo, hi, 1, A.2, md, 0⟩ :: rest) ret (sc + (md - lo)) R0
      set r0 := internD v chg h (2 * k) A.1 st with hr0
      obtain ⟨n1, s1, hn1, hs1, e1⟩ := ih (2 * k + 1) A.2 md hi r0.st
        (⟨h + 1, k, a, lo, hi, 2, A.2, md, r0.out⟩ :: rest) r0.out (sc + (md - lo) + s0) R1
      set r1 := internD v chg h (2 * k + 1) A.2 r0.st with hr1
      have eR : internD v chg (h + 1) k a st =
          ⟨(internPair (h + 1) k r0.out r1.out r1.st).1,
            (internPair (h + 1) k r0.out r1.out r1.st).2, 1 + r0.cnt + r1.cnt⟩ := by
        simp only [internD, hany, ↓reduceIte]
        rfl
      have hsum : h * (md - lo) + h * (hi - md) = h * (hi - lo) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hsucc : (h + 1) * (hi - lo) = h * (hi - lo) + (hi - lo) := by ring
      refine ⟨1 + (n1 + (1 + (n0 + 1))), (md - lo) + s0 + s1, by rw [eR]; dsimp only; omega,
        by omega, ?_⟩
      have st1 : dstep v chg ⟨newD (h + 1) k a lo hi :: rest, st, ret, sc⟩ =
          ⟨newD h (2 * k) A.1 lo md :: ⟨h + 1, k, a, lo, hi, 1, A.2, md, 0⟩ :: rest, st, ret,
            sc + (md - lo)⟩ := by
        simp [dstep, newD, hlt, hA, hmd, bdOf]
      have st2 : dstep v chg ⟨⟨h + 1, k, a, lo, hi, 1, A.2, md, 0⟩ :: rest, r0.st, r0.out,
            sc + (md - lo) + s0⟩ =
          ⟨newD h (2 * k + 1) A.2 md hi :: ⟨h + 1, k, a, lo, hi, 2, A.2, md, r0.out⟩ :: rest,
            r0.st, r0.out, sc + (md - lo) + s0⟩ := by
        simp [dstep]
      have st3 : dstep v chg ⟨⟨h + 1, k, a, lo, hi, 2, A.2, md, r0.out⟩ :: rest, r1.st, r1.out,
            sc + (md - lo) + s0 + s1⟩ =
          ⟨rest, (internD v chg (h + 1) k a st).st, (internD v chg (h + 1) k a st).out,
            sc + ((md - lo) + s0 + s1)⟩ := by
        rw [eR]; simp [dstep, Nat.add_assoc]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply]
      simp only [Function.iterate_one]
      rw [st1, e0, st2, e1, st3]
    · have hany : chg.any (inBlk (h + 1) k) = false := by
        cases e : chg.any (inBlk (h + 1) k)
        · rfl
        · exact absurd (hR.1 e) hlt
      refine ⟨1, 0, by simp [internD, hany], by omega, ?_⟩
      simp [internD, hany, dstep, newD, hlt]

public structure DFrmOK (H len : ℕ) (d : List DEnt) (f : DFrm) : Prop where
  node : NodeIn H f.h f.k
  a : RepOK d f.h f.k f.a
  rng : f.lo ≤ f.hi ∧ f.hi ≤ len
  ph : f.ph ≤ 2
  kid : f.ph ≠ 0 → 1 ≤ f.h ∧ RepOK d (f.h - 1) (2 * f.k + 1) f.ar ∧ f.lo ≤ f.md ∧ f.md ≤ f.hi
  left : f.ph = 2 → RepOK d (f.h - 1) (2 * f.k) f.l

@[expose] public def DLink (c p : DFrm) : Prop :=
  c.h + 1 = p.h ∧ ((p.ph = 1 ∧ c.k = 2 * p.k) ∨ (p.ph = 2 ∧ c.k = 2 * p.k + 1))

@[expose] public def DChain : List DFrm → Prop
  | c :: p :: rest => DLink c p ∧ DChain (p :: rest)
  | _ => True

@[expose] public def DRetOK (d : List DEnt) : List DFrm → ℕ → Prop
  | [], _ => True
  | f :: _, r => (f.ph = 1 → RepOK d (f.h - 1) (2 * f.k) r) ∧
      (f.ph = 2 → RepOK d (f.h - 1) (2 * f.k + 1) r)

public structure DCfgOK (H len : ℕ) (g : DCfg) : Prop where
  wf : WF g.st.dict g.st.fresh
  frames : ∀ f ∈ g.stk, DFrmOK H len g.st.dict f
  chain : DChain g.stk
  ret : DRetOK g.st.dict g.stk g.ret

theorem dRepOK_mono {d d' : List DEnt} (hs : d ⊆ d') {h k a : ℕ} (hr : RepOK d h k a) :
    RepOK d' h k a := let ⟨x, hx⟩ := hr; ⟨x, rep_mono hs hx⟩

theorem DFrmOK.mono {H len : ℕ} {d d' : List DEnt} (hs : d ⊆ d') {f : DFrm}
    (hf : DFrmOK H len d f) : DFrmOK H len d' f :=
  ⟨hf.node, dRepOK_mono hs hf.a, hf.rng, hf.ph,
    fun h ↦ let ⟨h1, h2, h3⟩ := hf.kid h; ⟨h1, dRepOK_mono hs h2, h3⟩,
    fun h ↦ dRepOK_mono hs (hf.left h)⟩

theorem dchain_tail {f : DFrm} {rest : List DFrm} (h : DChain (f :: rest)) : DChain rest := by
  cases rest with
  | nil => trivial
  | cons p rest => exact h.2

theorem dchain_head {f f' : DFrm} {rest : List DFrm} (h : DChain (f :: rest)) (e1 : f'.h = f.h)
    (e2 : f'.k = f.k) : DChain (f' :: rest) := by
  cases rest with
  | nil => trivial
  | cons p rest => exact ⟨⟨by rw [e1]; exact h.1.1, by rw [e2]; exact h.1.2⟩, h.2⟩

public theorem dchain_depth {H : ℕ} :
    ∀ (rest : List DFrm) (f : DFrm), DChain (f :: rest) → (∀ g ∈ f :: rest, g.h ≤ H) →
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

theorem dRepOK_kids {d : List DEnt} {fr : ℕ} (wf : WF d fr) {h k a : ℕ}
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

theorem dRepOK_bit (d : List DEnt) (k : ℕ) (p : Bool) : RepOK d 0 k (if p then 1 else 0) := by
  cases p
  · exact ⟨_, .leaf0 k⟩
  · exact ⟨_, .leaf1 k⟩

theorem dNodeIn_child {H h k : ℕ} (hn : NodeIn H (h + 1) k) :
    NodeIn H h (2 * k) ∧ NodeIn H h (2 * k + 1) := by
  obtain ⟨h1, h2⟩ := hn
  have e : H - h = (H - (h + 1)) + 1 := by omega
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> rw [e, pow_succ] <;> omega

theorem dcfgOK_pop {H len : ℕ} {f : DFrm} {rest : List DFrm} {st st' : PState} {ret sc sc' u : ℕ}
    (ok : DCfgOK H len ⟨f :: rest, st, ret, sc⟩) (wf : WF st'.dict st'.fresh)
    (sub : st.dict ⊆ st'.dict) (hu : RepOK st'.dict f.h f.k u) :
    DCfgOK H len ⟨rest, st', u, sc'⟩ where
  wf := wf
  frames := fun g hg ↦ (ok.frames g (List.mem_cons_of_mem _ hg)).mono sub
  chain := dchain_tail ok.chain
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

public theorem dcfgOK_step {H len : ℕ} (v : ℕ → Bool) (chg : List ℕ) {g : DCfg}
    (ok : DCfgOK H len g) : DCfgOK H len (dstep v chg g) := by
  obtain ⟨stk, st, ret, sc⟩ := g
  cases stk with
  | nil => exact ok
  | cons f rest =>
    obtain ⟨h, k, a, lo, hi, ph, ar, md, l⟩ := f
    have fo := ok.frames _ (List.mem_cons_self ..)
    have wf := ok.wf
    by_cases p0 : ph = 0
    · subst p0
      by_cases hlt : lo < hi
      · cases h with
        | zero =>
          have e : dstep v chg ⟨⟨0, k, a, lo, hi, 0, ar, md, l⟩ :: rest, st, ret, sc⟩ =
              ⟨rest, st, if v k then 1 else 0, sc⟩ := by
            simp [dstep, hlt]
          rw [e]
          exact dcfgOK_pop ok wf (fun _ h ↦ h) (dRepOK_bit _ _ _)
        | succ h =>
          set md' := scanF chg (bdOf (h + 1) k) (hi - lo) lo with hmd'
          have e : dstep v chg ⟨⟨h + 1, k, a, lo, hi, 0, ar, md, l⟩ :: rest, st, ret, sc⟩ =
              ⟨newD h (2 * k) (kids st.dict (h + 1) k a).1 lo md' ::
                ⟨h + 1, k, a, lo, hi, 1, (kids st.dict (h + 1) k a).2, md', l⟩ :: rest, st, ret,
                sc + (md' - lo)⟩ := by
            simp [dstep, hlt, hmd']
          rw [e]
          have m1 : lo ≤ md' := scanF_ge _ _ _ _
          have m2 : md' ≤ hi := by have := scanF_le chg (bdOf (h + 1) k) (hi - lo) lo; omega
          obtain ⟨ka1, ka2⟩ := dRepOK_kids wf fo.a
          obtain ⟨n1, -⟩ := dNodeIn_child fo.node
          have rg := fo.rng
          simp only at rg
          refine ⟨wf, ?_, ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, dchain_head ok.chain rfl rfl⟩,
            ⟨fun h ↦ absurd h (by simp [newD]), fun h ↦ absurd h (by simp [newD])⟩⟩
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨n1, ka1, ⟨m1, by simp only [newD]; omega⟩, by simp [newD], fun h ↦ absurd rfl h,
              fun h ↦ absurd h (by simp [newD])⟩
          rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨fo.node, fo.a, fo.rng, by simp, fun _ ↦ ⟨by simp, ka2, m1, m2⟩,
              fun h ↦ absurd h (by simp)⟩
          · exact ok.frames g (List.mem_cons_of_mem _ hg)
      · have e : dstep v chg ⟨⟨h, k, a, lo, hi, 0, ar, md, l⟩ :: rest, st, ret, sc⟩ =
            ⟨rest, st, a, sc⟩ := by
          simp [dstep, hlt]
        rw [e]
        exact dcfgOK_pop ok wf (fun _ h ↦ h) fo.a
    · have hr := ok.ret
      simp only [DRetOK] at hr
      obtain ⟨h1, kar, km1, km2⟩ := fo.kid p0
      simp only at h1 km1 km2
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at kar hr
      obtain ⟨-, n2⟩ := dNodeIn_child fo.node
      have rg := fo.rng
      simp only at rg
      by_cases p1 : ph = 1
      · subst p1
        have e : dstep v chg ⟨⟨h' + 1, k, a, lo, hi, 1, ar, md, l⟩ :: rest, st, ret, sc⟩ =
            ⟨newD h' (2 * k + 1) ar md hi :: ⟨h' + 1, k, a, lo, hi, 2, ar, md, ret⟩ :: rest, st,
              ret, sc⟩ := by
          simp [dstep]
        rw [e]
        refine ⟨wf, ?_, ⟨⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, dchain_head ok.chain rfl rfl⟩,
          ⟨fun h ↦ absurd h (by simp [newD]), fun h ↦ absurd h (by simp [newD])⟩⟩
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨n2, kar, ⟨km2, by simp only [newD]; omega⟩, by simp [newD], fun h ↦ absurd rfl h,
            fun h ↦ absurd h (by simp [newD])⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨fo.node, fo.a, fo.rng, by simp, fun _ ↦ ⟨by simp, kar, km1, km2⟩,
            fun _ ↦ by simpa using hr.1 rfl⟩
        · exact ok.frames g (List.mem_cons_of_mem _ hg)
      · have p2 : ph = 2 := by have := fo.ph; simp only at this; omega
        subst p2
        have e : dstep v chg ⟨⟨h' + 1, k, a, lo, hi, 2, ar, md, l⟩ :: rest, st, ret, sc⟩ =
            ⟨rest, (internPair (h' + 1) k l ret st).2, (internPair (h' + 1) k l ret st).1, sc⟩ := by
          simp [dstep]
        rw [e]
        obtain ⟨x, hx⟩ := fo.left rfl
        obtain ⟨y, hy⟩ := hr.2 rfl
        simp only [Nat.add_sub_cancel] at hx
        obtain ⟨pw, px, -, prep, -⟩ := internPair_spec wf hx hy
        exact dcfgOK_pop ok pw px.dict.subset ⟨_, prep⟩

theorem dInternPair_fresh (h k l r : ℕ) (st : PState) :
    st.fresh ≤ (internPair h k l r st).2.fresh ∧ (internPair h k l r st).2.fresh ≤ st.fresh + 1 := by
  unfold internPair
  split_ifs
  · simp
  · cases dLook h k l r st.dict <;> simp

public theorem dstep_mono (v : ℕ → Bool) (chg : List ℕ) (g : DCfg) :
    g.st.fresh ≤ (dstep v chg g).st.fresh ∧ (dstep v chg g).st.fresh ≤ g.st.fresh + 1 ∧
      g.sc ≤ (dstep v chg g).sc := by
  obtain ⟨stk, st, ret, sc⟩ := g
  cases stk with
  | nil => simp [dstep_nil]
  | cons f rest =>
    obtain ⟨h, k, a, lo, hi, ph, ar, md, l⟩ := f
    have := dInternPair_fresh h k l ret st
    simp only [dstep]
    split_ifs <;> simp only <;> omega

theorem diterate_sc (v : ℕ → Bool) (chg : List ℕ) :
    ∀ (n : ℕ) (g : DCfg), g.sc ≤ ((dstep v chg)^[n] g).sc
  | 0, g => le_rfl
  | n + 1, g => by
    rw [Function.iterate_succ_apply]
    exact le_trans (dstep_mono v chg g).2.2 (diterate_sc v chg n _)

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

public structure DLay38 (w : ℕ) (L : DictLayout38) (W S H V G len : ℕ) : Prop where
  ok : L.OK w
  ws : W + 15 ≤ S
  sk : S + 9 * (H + 1) ≤ L.X
  hb : H ≤ L.b
  vb : V + 2 ^ H ≤ W
  gb : G + len ≤ W

public structure FrameRepD {w : ℕ} (m : Mem w) (p : ℕ) (f : DFrm) : Prop where
  h : Holds m p f.h
  k : Holds m (p + 1) f.k
  a : Holds m (p + 2) f.a
  lo : Holds m (p + 3) f.lo
  hi : Holds m (p + 4) f.hi
  ph : Holds m (p + 5) f.ph
  ar : f.ph ≠ 0 → Holds m (p + 6) f.ar
  md : f.ph ≠ 0 → Holds m (p + 7) f.md
  l : f.ph = 2 → Holds m (p + 8) f.l

@[expose] public def StkRepD {w : ℕ} (m : Mem w) (S : ℕ) : List DFrm → Prop
  | [] => True
  | f :: rest => FrameRepD m (S + 9 * rest.length) f ∧ StkRepD m S rest

public structure DMRep {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : DCfg) (cD cC : ℕ) :
    Prop where
  dict : DictRep38 L m g.st cD cC
  depth : Holds m W g.stk.length
  ptr : Holds m (W + 1) (S + 9 * g.stk.length)
  ret : Holds m (W + 2) g.ret
  stk : StkRepD m S g.stk

@[expose] public def WrDT (L : DictLayout38) (W S T i : ℕ) : Prop :=
  (W ≤ i ∧ i < S) ∨ (T ≤ i ∧ i < L.X + 8) ∨ (L.Cd ≤ i ∧ i < L.Cd + 17) ∨
    (L.Bd ≤ i ∧ i < L.Bd + 4 * L.capD) ∨ (L.inv ≤ i ∧ i < L.inv + 2 * L.capI)

@[expose] public def WrD38 (L : DictLayout38) (W i : ℕ) : Prop :=
  (W ≤ i ∧ i < L.X + 8) ∨ (L.Cd ≤ i ∧ i < L.Cd + 17) ∨ (L.Bd ≤ i ∧ i < L.Bd + 4 * L.capD) ∨
    (L.inv ≤ i ∧ i < L.inv + 2 * L.capI)

section Frames
variable {w : ℕ} {m m₁ m₂ : Mem w}

public theorem wrDT_wr {L : DictLayout38} {W S T i : ℕ} (hS : S ≤ L.X) (hT : W ≤ T)
    (h : WrDT L W S T i) : WrD38 L W i := by
  unfold WrDT at h; unfold WrD38
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h.1, by omega⟩
  · exact Or.inl ⟨by omega, h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

public theorem FrameRepD.congr {p : ℕ} {f : DFrm} (h : FrameRepD m₁ p f)
    (same : ∀ j, j < 9 → m₂ (BitVec.ofNat w (p + j)) = m₁ (BitVec.ofNat w (p + j))) :
    FrameRepD m₂ p f where
  h := by have := same 0 (by omega); simp only [Nat.add_zero] at this; exact this.trans h.h
  k := (same 1 (by omega)).trans h.k
  a := (same 2 (by omega)).trans h.a
  lo := (same 3 (by omega)).trans h.lo
  hi := (same 4 (by omega)).trans h.hi
  ph := (same 5 (by omega)).trans h.ph
  ar := fun e ↦ (same 6 (by omega)).trans (h.ar e)
  md := fun e ↦ (same 7 (by omega)).trans (h.md e)
  l := fun e ↦ (same 8 (by omega)).trans (h.l e)

public theorem StkRepD.congr {S : ℕ} :
    ∀ {fs : List DFrm}, StkRepD m₁ S fs → S + 9 * fs.length ≤ 2 ^ w →
      (∀ i, i < 2 ^ w → S ≤ i → i < S + 9 * fs.length →
        m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i)) → StkRepD m₂ S fs
  | [], _, _, _ => trivial
  | f :: rest, ⟨hf, hr⟩, fit, same => by
    simp only [List.length_cons] at fit same
    exact ⟨hf.congr fun j hj ↦ same _ (by omega) (by omega) (by omega),
      StkRepD.congr hr (by omega) fun i fi li ui ↦ same i fi li (by omega)⟩

end Frames

@[expose] public def pushD (W : ℕ) : Stmt :=
  .seq (storeWordDeref (W + 4) (W + 1) 0)
  (.seq (storeWordDeref (W + 5) (W + 1) 1)
  (.seq (storeWordDeref (W + 6) (W + 1) 2)
  (.seq (storeWordDeref (W + 7) (W + 1) 3)
  (.seq (storeWordDeref (W + 8) (W + 1) 4)
  (.seq (storeConstCell 0 (W + 9))
  (.seq (storeWordDeref (W + 9) (W + 1) 5)
  (.seq (addConstCell (W + 1) (W + 1) 9) (addConstCell W W 1))))))))

@[expose] public def popD (W : ℕ) : Stmt :=
  .seq (subConstCell (W + 1) (W + 1) 9) (subConstCell W W 1)

@[expose] public def flagD (W G : ℕ) : Stmt :=
  .seq (wordOpCells .lt (W + 12) (W + 10) (W + 14))
  (iteCell (W + 12) (storeConstCell 0 (W + 12))
    (.seq (addConstCell (W + 13) (W + 10) G)
    (.seq (derefWordCell (W + 13) 0 (W + 13)) (wordOpCells .lt (W + 12) (W + 13) (W + 11)))))

@[expose] public def scanD (W G : ℕ) : Stmt :=
  .seq (flagD W G) (whileCell (W + 12) (.seq (addConstCell (W + 10) (W + 10) 1) (flagD W G)))

@[expose] public def ret0D (W : ℕ) : Stmt :=
  .seq (derefWordCell (W + 3) 2 (W + 2)) (popD W)

@[expose] public def leafD (W V : ℕ) : Stmt :=
  .seq (derefWordCell (W + 3) 1 (W + 13))
  (.seq (addConstCell (W + 13) (W + 13) V)
  (.seq (derefWordCell (W + 13) 0 (W + 2)) (popD W)))

@[expose] public def innerD (W : ℕ) (L : DictLayout38) (G : ℕ) : Stmt :=
  .seq (derefWordCell (W + 3) 2 (L.X + 3))
  (.seq (kids38 L)
  (.seq (copyWordCell (L.X + 4) (W + 6))
  (.seq (storeWordDeref (L.X + 5) (W + 3) 6)
  (.seq (derefWordCell (W + 3) 0 (W + 4))
  (.seq (subConstCell (W + 4) (W + 4) 1)
  (.seq (derefWordCell (W + 3) 1 (W + 5))
  (.seq (wordOpCells .add (W + 5) (W + 5) (W + 5))
  (.seq (addConstCell (W + 11) (W + 5) 1)
  (.seq (storeConstCell 1 (W + 12))
  (.seq (wordOpCells .shiftLeft (W + 12) (W + 12) (W + 4))
  (.seq (mulCells (W + 11) (W + 11) (W + 12))
  (.seq (scanD W G)
  (.seq (storeWordDeref (W + 10) (W + 3) 7)
  (.seq (storeConstCell 1 (W + 9))
  (.seq (storeWordDeref (W + 9) (W + 3) 5)
  (.seq (derefWordCell (W + 3) 3 (W + 7))
  (.seq (copyWordCell (W + 10) (W + 8)) (pushD W))))))))))))))))))

@[expose] public def phase0D (W : ℕ) (L : DictLayout38) (V G : ℕ) : Stmt :=
  .seq (derefWordCell (W + 3) 3 (W + 10))
  (.seq (derefWordCell (W + 3) 4 (W + 14))
  (.seq (wordOpCells .lt (W + 9) (W + 10) (W + 14))
  (iteCell (W + 9) (ret0D W)
    (.seq (derefWordCell (W + 3) 0 (W + 9)) (iteCell (W + 9) (leafD W V) (innerD W L G))))))

@[expose] public def phase1D (W : ℕ) : Stmt :=
  .seq (storeWordDeref (W + 2) (W + 3) 8)
  (.seq (storeConstCell 2 (W + 9))
  (.seq (storeWordDeref (W + 9) (W + 3) 5)
  (.seq (derefWordCell (W + 3) 0 (W + 4))
  (.seq (subConstCell (W + 4) (W + 4) 1)
  (.seq (derefWordCell (W + 3) 1 (W + 5))
  (.seq (wordOpCells .add (W + 5) (W + 5) (W + 5))
  (.seq (addConstCell (W + 5) (W + 5) 1)
  (.seq (derefWordCell (W + 3) 6 (W + 6))
  (.seq (derefWordCell (W + 3) 7 (W + 7))
  (.seq (derefWordCell (W + 3) 4 (W + 8)) (pushD W)))))))))))

@[expose] public def phase2D (W : ℕ) (L : DictLayout38) : Stmt :=
  .seq (derefWordCell (W + 3) 0 L.Cd)
  (.seq (derefWordCell (W + 3) 1 (L.Cd + 1))
  (.seq (derefWordCell (W + 3) 8 (L.Cd + 2))
  (.seq (copyWordCell (W + 2) (L.Cd + 3))
  (.seq (internPair38 L)
  (.seq (copyWordCell (L.Cd + 6) (W + 2)) (popD W))))))

@[expose] public def bodyD (W : ℕ) (L : DictLayout38) (V G : ℕ) : Stmt :=
  .seq (subConstCell (W + 3) (W + 1) 9)
  (.seq (derefWordCell (W + 3) 5 (W + 9))
  (iteCell (W + 9) (phase0D W L V G)
    (.seq (subConstCell (W + 9) (W + 9) 1) (iteCell (W + 9) (phase1D W) (phase2D W L)))))

@[expose] public def internD38 (L : DictLayout38) (W S V G : ℕ) : Stmt :=
  .seq (storeConstCell 0 (W + 2))
  (.seq (storeConstCell 0 W)
  (.seq (storeConstCell S (W + 1))
  (.seq (pushD W) (whileCell W (bodyD W L V G)))))

@[expose] public def internCol38 (L : DictLayout38) (W S V G H : ℕ) : Stmt :=
  .seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5))
  (.seq (storeConstCell 0 (W + 6))
  (.seq (storeConstCell 0 (W + 7)) (internD38 L W S V G))))

section PushPop
variable {w : ℕ} {m : Mem w}

public theorem pushD_spec {W p d h k a lo hi : ℕ} (fit : p + 9 < 2 ^ w) (fitW : W + 15 < 2 ^ w)
    (disj : W + 15 ≤ p) (dC : Holds m W d) (pC : Holds m (W + 1) p) (hC : Holds m (W + 4) h)
    (kC : Holds m (W + 5) k) (aC : Holds m (W + 6) a) (loC : Holds m (W + 7) lo)
    (hiC : Holds m (W + 8) hi) :
    MemSpec (pushD W) m fun c m' ↦ c = 57 ∧ Holds m' W (d + 1) ∧ Holds m' (W + 1) (p + 9) ∧
      FrameRepD m' p (newD h k a lo hi) ∧
      ∀ i, i < 2 ^ w → i ≠ W → i ≠ W + 1 → i ≠ W + 9 → (i < p ∨ p + 6 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  unfold pushD
  mstep storeWordDeref_spec hC pC
  mstep storeWordDeref_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w a) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w lo) (by hread) (by hread)
  mstep storeWordDeref_spec (v := BitVec.ofNat w hi) (by hread) (by hread)
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 0) (by hread) (by hread)
  mstep addConstCell_spec (by hread)
  mlast addConstCell_spec (by hread)
  refine ⟨rfl, by hread, by hread, ⟨by hread, by hread, by hread, by hread, by hread, by hread,
    fun e ↦ absurd rfl e, fun e ↦ absurd rfl e, fun e ↦ absurd e (by simp [newD])⟩, ?_⟩
  intro i fi n1 n2 n3 n4
  simp (disch := omega) only [cellUpdate_other]

public theorem popD_spec {W p d : ℕ} (fitW : W + 15 < 2 ^ w) (hd : 1 ≤ d) (hp : 9 ≤ p)
    (dC : Holds m W d) (pC : Holds m (W + 1) p) :
    MemSpec (popD W) m fun c m' ↦ c = 12 ∧ Holds m' W (d - 1) ∧ Holds m' (W + 1) (p - 9) ∧
      ∀ i, i < 2 ^ w → i ≠ W → i ≠ W + 1 → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  unfold popD
  mstep subConstCell_spec pC
  mlast subConstCell_spec (by hread)
  refine ⟨rfl, by hread, by hread, ?_⟩
  intro i fi n1 n2
  simp (disch := omega) only [cellUpdate_other]

theorem evalAdd {a c : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (a + c))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem flagD_spec {W G len J hi bd : ℕ} {chg : List ℕ} (fitW : W + 15 < 2 ^ w)
    (gb : G + len ≤ W) (hhi : hi ≤ len) (hJ : J ≤ hi)
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ j, gAt chg j < 2 ^ w)
    (bdw : bd < 2 ^ w) (jC : Holds m (W + 10) J) (hC : Holds m (W + 14) hi)
    (bC : Holds m (W + 11) bd) :
    MemSpec (flagD W G) m fun c m' ↦
      Holds m' (W + 12) (if J < hi ∧ gAt chg J < bd then 1 else 0) ∧
      (∀ i, i < 2 ^ w → i ≠ W + 12 → i ≠ W + 13 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 30 := by
  unfold flagD
  mstep wordOpCells_spec jC hC (eval_lt_ofNat (by omega) (by omega))
  by_cases hJh : J < hi
  · rw [ite_eq_left hJh]
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by hread)
      (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    mstep addConstCell_spec (by hread)
    have gJ := gC J (by omega)
    mstep derefWordCell_spec (v := BitVec.ofNat w (gAt chg J)) (by hread)
      (by rw [show J + G + 0 = G + J by omega]; hread)
    mlast wordOpCells_spec (by hread) (by hread) (eval_lt_ofNat (gB J) bdw)
    refine ⟨?_, ?_, by omega⟩
    · by_cases hg : gAt chg J < bd
      · simp only [hJh, hg, and_self, ite_true]; hread
      · simp only [hJh, hg, and_false, ite_false]; hread
    · intro i fi n1 n2
      simp (disch := omega) only [cellUpdate_other]
  · rw [ite_eq_right hJh]
    refine MemSpec.iteCell_zero (by hread) ?_ (by omega)
    mlast storeConstCell_spec
    refine ⟨?_, ?_, by omega⟩
    · simp only [hJh, false_and, ite_false]; hread
    · intro i fi n1 n2
      simp (disch := omega) only [cellUpdate_other]

public theorem scanD_spec {W G len lo hi bd : ℕ} {chg : List ℕ} (fitW : W + 15 < 2 ^ w)
    (gb : G + len ≤ W) (hhi : hi ≤ len) (hlo : lo ≤ hi)
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ j, gAt chg j < 2 ^ w)
    (bdw : bd < 2 ^ w) (jC : Holds m (W + 10) lo) (hC : Holds m (W + 14) hi)
    (bC : Holds m (W + 11) bd) :
    MemSpec (scanD W G) m fun c m' ↦ Holds m' (W + 10) (scanF chg bd (hi - lo) lo) ∧
      (∀ i, i < 2 ^ w → i ≠ W + 10 → i ≠ W + 12 → i ≠ W + 13 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      c ≤ 40 * (scanF chg bd (hi - lo) lo - lo) + 33 := by
  set md := scanF chg bd (hi - lo) lo with hmd
  unfold scanD
  refine MemSpec.bind (flagD_spec fitW gb hhi hlo gC gB bdw jC hC bC) ?_
  rintro c1 m1 ⟨f1, fr1, hc1⟩
  let Inv : ℕ → Mem w → Prop := fun J m' ↦ lo ≤ J ∧ J ≤ hi ∧ scanF chg bd (hi - J) J = md ∧
    Holds m' (W + 10) J ∧ Holds m' (W + 12) (if J < hi ∧ gAt chg J < bd then 1 else 0) ∧
    ∀ i, i < 2 ^ w → i ≠ W + 10 → i ≠ W + 12 → i ≠ W + 13 →
      m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)
  have hw1 : 1 < 2 ^ w := by omega
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) Inv (fun J ↦ hi - J) (fun J ↦ 40 * (md - J))
    (by omega) ?_ ?_ (g := lo) ⟨le_rfl, hlo, rfl, by hrd [fr1], f1,
      fun i fi n1 n2 n3 ↦ fr1 i fi n2 n3⟩) ?_
  · rintro J m' ⟨-, -, -, -, h5, -⟩
    exact ⟨_, h5⟩
  · rintro J m' v ⟨i1, i2, i3, i4, i5, i6⟩ hv hz
    have h5 : m' (BitVec.ofNat w (W + 12)) = some (.word (BitVec.ofNat w
        (if J < hi ∧ gAt chg J < bd then 1 else 0))) := i5
    rw [hv] at h5
    have hP : J < hi ∧ gAt chg J < bd := by
      by_contra hp
      rw [ite_eq_right hp] at h5
      exact hz (Value.word.inj (Option.some.inj h5))
    have hstep := scanF_step (chg := chg) hP.1 hP.2
    have hge := scanF_ge chg bd (hi - (J + 1)) (J + 1)
    mstep addConstCell_spec i4
    refine MemSpec.mono (flagD_spec (J := J + 1) fitW gb hhi (by omega)
      (fun j hj ↦ by have := gC j hj; have e := i6 (G + j) (by omega) (by omega) (by omega)
                         (by omega); hrd [e]) gB bdw (by hread)
      (by have e := i6 (W + 14) (by omega) (by omega) (by omega) (by omega); hrd [e])
      (by have e := i6 (W + 11) (by omega) (by omega) (by omega) (by omega); hrd [e])) ?_
    rintro c2 m2 ⟨g1, g2, g3⟩
    refine ⟨J + 1, ⟨by omega, by omega, by rw [← hstep, i3], by hrd [g2], g1, ?_⟩, by omega, ?_⟩
    · intro i fi n1 n2 n3
      rw [g2 i fi n2 n3]
      simp (disch := omega) only [cellUpdate_other]
      exact i6 i fi n1 n2 n3
    · have : J + 1 ≤ md := by rw [← i3, hstep]; exact hge
      omega
  · rintro c m' ⟨J, ⟨i1, i2, i3, i4, i5, i6⟩, hz, hc⟩
    have h5 : m' (BitVec.ofNat w (W + 12)) = some (.word (BitVec.ofNat w
        (if J < hi ∧ gAt chg J < bd then 1 else 0))) := i5
    rw [hz] at h5
    have hP : ¬ (J < hi ∧ gAt chg J < bd) := by
      intro hp
      rw [ite_eq_left hp] at h5
      exact ofNat_word_ne_zero one_pos hw1 (Value.word.inj (Option.some.inj h5)).symm
    have e := scanF_done (chg := chg) (bd := bd) hP
    rw [i3] at e
    refine ⟨by rw [e]; exact i4, i6, ?_⟩
    have := scanF_ge chg bd (hi - lo) lo
    omega

end PushPop

@[expose] public def DStepPost {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : DCfg)
    (cD cC dD T B : ℕ) : ℕ → Mem w → Prop := fun c m' ↦ ∃ cD',
  DMRep L W S m' g cD' cC ∧ cD ≤ cD' ∧ cD' ≤ cD + dD ∧ Only (WrDT L W S T) m m' ∧ c ≤ B

theorem DStepPost.pre {w : ℕ} {L : DictLayout38} {W S : ℕ} {m₀ m m' : Mem w} {g : DCfg}
    {cD₀ cD cC dD dD₀ T B B₀ c c' : ℕ} (o : Only (WrDT L W S T) m₀ m)
    (hD : cD₀ ≤ cD) (hD' : cD + dD ≤ cD₀ + dD₀)
    (h : DStepPost L W S m g cD cC dD T B c m') (hB : c ≤ B → c' ≤ B₀) :
    DStepPost L W S m₀ g cD₀ cC dD₀ T B₀ c' m' := by
  obtain ⟨cD', R, h1, h2, o', hc⟩ := h
  exact ⟨cD', R, by omega, by omega, o.trans o', hB hc⟩

theorem top_factsD {H len : ℕ} {f : DFrm} {rest : List DFrm} {st : PState} {ret sc : ℕ}
    (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩) :
    DFrmOK H len st.dict f ∧ f.h + rest.length ≤ H :=
  ⟨C.frames _ (List.mem_cons_self ..),
    dchain_depth rest f C.chain fun g hg ↦ (C.frames g hg).node.1⟩

theorem gAt_lt {chg : List ℕ} {H : ℕ} (hb : ∀ x ∈ chg, x < 2 ^ H) (j : ℕ) : gAt chg j < 2 ^ H := by
  by_cases hj : j < chg.length
  · rw [gAt_eq hj]; exact hb _ (List.getElem_mem hj)
  · have h0 : chg[j]? = none := List.getElem?_eq_none (by omega)
    have : gAt chg j = 0 := by simp [gAt, List.getD_eq_getElem?_getD, h0]
    rw [this]; exact Nat.two_pow_pos H

theorem bdOf_lt {H h k : ℕ} (h1 : 1 ≤ h) (hn : NodeIn H h k) : bdOf h k < 2 ^ H := by
  obtain ⟨hh, hk⟩ := hn
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, H = d + h' + 1 := ⟨H - h' - 1, by omega⟩
  have e1 : d + h' + 1 - (h' + 1) = d := by omega
  rw [e1] at hk
  unfold bdOf
  rw [Nat.add_sub_cancel]
  have : 2 * k + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
  calc (2 * k + 1) * 2 ^ h' < 2 ^ (d + 1) * 2 ^ h' :=
        Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos h')
    _ = 2 ^ (d + h' + 1) := by rw [← pow_add]; congr 1; omega

theorem pow_H {w : ℕ} {L : DictLayout38} {H : ℕ} (ok : L.OK w) (hb : H ≤ L.b) :
    2 * 2 ^ H ≤ 2 ^ w := by
  have := pow_fit ok
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  omega

theorem intern_onlyD {w : ℕ} {L : DictLayout38} {W S T : ℕ} {m m' : Mem w} (ok : L.OK w)
    (hT : T ≤ L.X) {fr cD' : ℕ} (hfr : fr + 1 < L.capI) (hcD : cD' ≤ L.capD)
    (s1 : Same 0 L.X m m') (s2 : Same (L.X + 3) (L.Cd + 4) m m') (s3 : Same (L.Cd + 17) L.Bd m m')
    (s4 : Same (L.Bd + 4 * cD') (L.inv + 2 * fr) m m')
    (s5 : Same (L.inv + 2 * fr + 2) (2 ^ w) m m') : Only (WrDT L W S T) m m' := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ok
  intro i fi hi
  unfold WrDT at hi
  by_cases h1 : i < L.X
  · exact s1 i fi (by omega) h1
  by_cases h2 : i < L.Cd
  · exact s2 i fi (by omega) (by omega)
  by_cases h3 : i < L.Bd
  · exact s3 i fi (by omega) h3
  by_cases h4 : i < L.inv
  · exact s4 i fi (by omega) (by omega)
  · exact s5 i fi (by omega) fi

theorem DMRep.upd {w : ℕ} {L : DictLayout38} {W S : ℕ} {m : Mem w} {g : DCfg} {cD cC a : ℕ}
    {x : Value w} (R : DMRep L W S m g cD cC) (ok : L.OK w) (hX : S + 9 * g.stk.length ≤ L.X)
    (h1 : W + 3 ≤ a) (h2 : a < S) : DMRep L W S (cellUpdate m a x) g cD cC := by
  have okk := ok
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := okk
  exact
    { dict := R.dict.congr ok fun i fi ho ↦ by
        unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]
      depth := by have := R.depth; hread
      ptr := by have := R.ptr; hread
      ret := by have := R.ret; hread
      stk := R.stk.congr (by omega) fun i fi li ui ↦ by
        simp (disch := omega) only [cellUpdate_other] }

section Phase0
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

set_option maxHeartbeats 4000000 in

public theorem ret0D_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p0 : f.ph = 0) (hge : ¬ f.lo < f.hi) (T3 : Holds m (W + 3) (S + 9 * rest.length)) :
    MemSpec (ret0D W) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC 0
      (S + 9 * rest.length) 19) := by
  obtain ⟨-, dep⟩ := top_factsD C
  have e : dstep v chg ⟨f :: rest, st, ret, sc⟩ = ⟨rest, st, f.a, sc⟩ := by simp [dstep, p0, hge]
  rw [e]
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  have fa := FR.a
  have dC := R.depth
  have pC := R.ptr
  simp only [List.length_cons] at dC pC
  unfold ret0D
  mstep derefWordCell_spec (v := BitVec.ofNat w f.a) T3 fa
  refine MemSpec.mono (popD_spec (p := S + 9 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, ?_, by omega⟩
  · refine R.dict.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · simpa using dC'
  · rw [show S + 9 * rest.length = S + 9 * (rest.length + 1) - 9 by omega]; exact pC'
  · exact (same (W + 2) (by omega) (by omega) (by omega)).trans (by hread)
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi hi
    unfold WrDT at hi
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 4000000 in

public theorem leafD_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p0 : f.ph = 0) (hlt : f.lo < f.hi) (h0 : f.h = 0)
    (T3 : Holds m (W + 3) (S + 9 * rest.length)) :
    MemSpec (leafD W V) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC 0
      (S + 9 * rest.length) 32) := by
  obtain ⟨fo, dep⟩ := top_factsD C
  have e : dstep v chg ⟨f :: rest, st, ret, sc⟩ = ⟨rest, st, if v f.k then 1 else 0, sc⟩ := by
    simp [dstep, p0, hlt, h0]
  rw [e]
  have hk : f.k < 2 ^ H := by have := fo.node.2; rw [h0, Nat.sub_zero] at this; exact this
  have vk := vC f.k hk
  have okk := lay.ok
  have pH := pow_H okk lay.hb
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  have fk := FR.k
  have dC := R.depth
  have pC := R.ptr
  simp only [List.length_cons] at dC pC
  unfold leafD
  mstep derefWordCell_spec (v := BitVec.ofNat w f.k) T3 fk
  mstep addConstCell_spec (a := f.k) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w (if v f.k then 1 else 0)) (by hread)
    (by rw [show f.k + V + 0 = V + f.k by omega]; hread)
  refine MemSpec.mono (popD_spec (p := S + 9 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, ?_, by omega⟩
  · refine R.dict.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · simpa using dC'
  · rw [show S + 9 * rest.length = S + 9 * (rest.length + 1) - 9 by omega]; exact pC'
  · exact (same (W + 2) (by omega) (by omega) (by omega)).trans (by hread)
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi hi
    unfold WrDT at hi
    rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 16000000 in

public theorem innerD_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ x ∈ chg, x < 2 ^ H)
    {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p0 : f.ph = 0) (hlt : f.lo < f.hi) (hpos : f.h ≠ 0)
    (T3 : Holds m (W + 3) (S + 9 * rest.length)) (lC : Holds m (W + 10) f.lo)
    (hC : Holds m (W + 14) f.hi) :
    MemSpec (innerD W L G) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC 0
      (S + 9 * rest.length) (216 + 40 * ((dstep v chg ⟨f :: rest, st, ret, sc⟩).sc - sc))) := by
  obtain ⟨fo, dep⟩ := top_factsD C
  have hbd := bdOf_lt (by omega) fo.node
  obtain ⟨h, k, a, lo, hi, ph, ar, md, l⟩ := f
  simp only at p0 hpos hlt lC hC dep hbd
  subst p0
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  set md' := scanF chg (bdOf (h' + 1) k) (hi - lo) lo with hmd'
  have e : dstep v chg ⟨⟨h' + 1, k, a, lo, hi, 0, ar, md, l⟩ :: rest, st, ret, sc⟩ =
      ⟨newD h' (2 * k) (kids st.dict (h' + 1) k a).1 lo md' ::
        ⟨h' + 1, k, a, lo, hi, 1, (kids st.dict (h' + 1) k a).2, md', l⟩ :: rest, st, ret,
        sc + (md' - lo)⟩ := by
    simp [dstep, hlt, hmd']
  rw [e]
  simp only [Nat.add_sub_cancel_left]
  have rg := fo.rng
  simp only at rg
  have m1 : lo ≤ md' := scanF_ge _ _ _ _
  have m2 : md' ≤ hi := by have := scanF_le chg (bdOf (h' + 1) k) (hi - lo) lo; omega
  obtain ⟨xa, hxa⟩ := fo.a
  have okk := lay.ok
  have pH := pow_H okk lay.hb
  have pf := pow_fit okk
  have gB' : ∀ j, gAt chg j < 2 ^ w := fun j ↦ by have := gAt_lt gB j; omega
  have hHw : H < w := by have := lay.hb; have := okk.bw; omega
  have hh2 : 2 ^ h' < 2 ^ w := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show h' ≤ H by omega); omega
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, f2, f3, f4, f5, -, -, -⟩ := FR
  simp only at f0 f1 f2 f3 f4 f5
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold innerD
  mstep derefWordCell_spec (v := BitVec.ofNat w a) T3 f2
  refine MemSpec.bind (kids38_spec (h := h' + 1) (k := k) okk (R.dict.congr okk fun i fi ho ↦ by
    unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]) C.wf
    (kids_pre_of_rep hxa) (by hread)) ?_
  rintro c1 m1' ⟨k1, k2, R1, keep, hc1⟩
  have kp : ∀ i, i < 2 ^ w → (i < L.X + 4 ∨ L.X + 7 ≤ i) →
      m1' (BitVec.ofNat w i) = cellUpdate m (L.X + 3) (.word (BitVec.ofNat w a)) (BitVec.ofNat w i) :=
    fun i fi hi ↦ keep i fi (Nat.zero_le _) hi
  mstep copyWordCell_spec k1
  mstep storeWordDeref_spec (v := BitVec.ofNat w (kids st.dict (h' + 1) k a).2) (by hread)
    (by hrd [kp])
  mstep derefWordCell_spec (v := BitVec.ofNat w (h' + 1)) (by hrd [kp]) (by hrd [kp])
  mstep subConstCell_spec (a := h' + 1) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hrd [kp]) (by hrd [kp])
  mstep wordOpCells_spec (a := BitVec.ofNat w k) (b := BitVec.ofNat w k) (by hread) (by hread)
    evalAdd
  mstep addConstCell_spec (a := k + k) (by hread)
  mstep storeConstCell_spec
  mstep wordOpCells_spec (by hread) (by hread) (eval_shiftLeft_one (H := h') (by omega) hh2
    (by omega))
  mstep mulCells_spec (a := k + k + 1) (b := 2 ^ h') (by hread) (by hread)
  have ebd : (k + k + 1) * 2 ^ h' = bdOf (h' + 1) k := by unfold bdOf; rw [Nat.add_sub_cancel]; ring
  rw [ebd]
  refine MemSpec.bind (scanD_spec (lo := lo) (hi := hi) (bd := bdOf (h' + 1) k) (chg := chg)
    (by omega) gb (by omega) (by omega)
    (fun j hj ↦ by have := gC j hj; hrd [kp]) gB' (by omega) (by hrd [kp]) (by hrd [kp])
    (by hread)) ?_
  rintro c2 m2 ⟨s1, sfr, hc2⟩
  rw [← hmd'] at s1 hc2
  mstep storeWordDeref_spec s1 (by hrd [sfr, kp])
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 1) (by hread) (by hrd [sfr, kp])
  mstep derefWordCell_spec (v := BitVec.ofNat w lo) (by hrd [sfr, kp]) (by hrd [sfr, kp])
  mstep copyWordCell_spec (by hread)
  refine MemSpec.mono (pushD_spec (p := S + 9 * (rest.length + 1)) (d := rest.length + 1)
    (h := h') (k := k + k) (a := (kids st.dict (h' + 1) k a).1) (lo := lo) (hi := md')
    (by omega) (by omega) (by omega) (by hrd [sfr, kp]) (by hrd [sfr, kp]) (by hrd [sfr, kp])
    (by hrd [sfr, kp]) (by hrd [sfr, kp]) (by hrd [sfr, kp]) (by hrd [sfr, kp])) ?_
  rintro c m' ⟨rfl, dC', pC', FN, same⟩
  have e2 : k + k = 2 * k := by ring
  rw [e2] at FN
  refine ⟨cD, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, ?_, by omega⟩
  · refine R1.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    simp (disch := omega) only [same, cellUpdate_other, sfr]
  · simpa using dC'
  · simp only [List.length_cons]
    rw [show S + 9 * (rest.length + 1 + 1) = S + 9 * (rest.length + 1) + 9 by ring]
    exact pC'
  · hrd [same, sfr, kp]
  · refine ⟨by simpa using FN, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun h ↦ ?_⟩, ?_⟩
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · hrd [same, sfr, kp]
    · simp at h
    · refine SR.congr (by omega) fun i fi li ui ↦ ?_
      simp (disch := omega) only [same, cellUpdate_other, sfr, kp]
  · intro i fi hi
    unfold WrDT at hi
    simp (disch := omega) only [same, cellUpdate_other, sfr, kp]

end Phase0

section Phase0b
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

set_option maxHeartbeats 8000000 in

public theorem phase0D_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ x ∈ chg, x < 2 ^ H)
    {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p0 : f.ph = 0) (T3 : Holds m (W + 3) (S + 9 * rest.length)) :
    MemSpec (phase0D W L V G) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC 0
      (S + 9 * rest.length) (250 + 40 * ((dstep v chg ⟨f :: rest, st, ret, sc⟩).sc - sc))) := by
  obtain ⟨fo, dep⟩ := top_factsD C
  have rg := fo.rng
  have okk := lay.ok
  have lay' := lay
  have pH := pow_H okk lay.hb
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  have hX : S + 9 * (f :: rest).length ≤ L.X := by simp only [List.length_cons]; omega
  have FR := R.stk.1
  have f0 := FR.h
  have f3 := FR.lo
  have f4 := FR.hi
  unfold phase0D
  mstep derefWordCell_spec (v := BitVec.ofNat w f.lo) T3 f3
  mstep derefWordCell_spec (v := BitVec.ofNat w f.hi) (by hread) (by hread)
  mstep wordOpCells_spec (by hread) (by hread) (eval_lt_ofNat (a := f.lo) (b := f.hi)
    (by omega) (by omega))
  have M3 := ((R.upd (x := .word (BitVec.ofNat w f.lo)) okk hX (a := W + 10) (by omega)
    (by omega)).upd (x := .word (BitVec.ofNat w f.hi)) okk hX (a := W + 14) (by omega)
    (by omega)).upd (x := .word (BitVec.ofNat w (if f.lo < f.hi then 1 else 0))) okk hX
    (a := W + 9) (by omega) (by omega)
  have o0 := ((Only.refl (WrDT L W S (S + 9 * rest.length)) m).upd
    (v := .word (BitVec.ofNat w f.lo)) (a := W + 10) (by unfold WrDT; omega) (by omega)).upd
    (v := .word (BitVec.ofNat w f.hi)) (a := W + 14) (by unfold WrDT; omega) (by omega) |>.upd
    (v := .word (BitVec.ofNat w (if f.lo < f.hi then 1 else 0))) (a := W + 9)
    (by unfold WrDT; omega) (by omega)
  by_cases hlt : f.lo < f.hi
  · rw [ite_eq_left hlt] at M3 o0 ⊢
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by hread)
      (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    mstep derefWordCell_spec (v := BitVec.ofNat w f.h) (by hread) (by hread)
    have M4 := M3.upd (x := .word (BitVec.ofNat w f.h)) okk hX (a := W + 9) (by omega) (by omega)
    have o4 := o0.upd (v := .word (BitVec.ofNat w f.h)) (a := W + 9) (by unfold WrDT; omega)
      (by omega)
    by_cases h0 : f.h = 0
    · refine MemSpec.iteCell_zero (by rw [h0] at f0 ⊢; hread) ?_ (by omega)
      refine MemSpec.mono (leafD_spec (chg := chg) lay' (fun i hi ↦ by have := vC i hi; hread)
        M4 C p0 hlt h0 (by hread)) ?_
      intro c m' hp
      exact DStepPost.pre o4 le_rfl (by omega) hp (by omega)
    · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w f.h) (by hread)
        (ofNat_word_ne_zero (Nat.pos_of_ne_zero h0) (by omega)) ?_ (by omega)
      refine MemSpec.mono (innerD_spec (v := v) lay' (fun j hj ↦ by have := gC j hj; hread) gB M4 C p0
        hlt h0 (by hread) (by hread) (by hread)) ?_
      intro c m' hp
      exact DStepPost.pre o4 le_rfl (by omega) hp (by omega)
  · rw [ite_eq_right hlt] at M3 o0 ⊢
    refine MemSpec.iteCell_zero (by hread) ?_ (by omega)
    refine MemSpec.mono (ret0D_spec (v := v) (chg := chg) lay' M3 C p0 hlt (by hread)) ?_
    intro c m' hp
    exact DStepPost.pre o0 le_rfl (by omega) hp (by omega)

end Phase0b

section Phase12
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

set_option maxHeartbeats 8000000 in

public theorem phase1D_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p1 : f.ph = 1) (T3 : Holds m (W + 3) (S + 9 * rest.length)) :
    MemSpec (phase1D W) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC 0
      (S + 9 * rest.length) 128) := by
  obtain ⟨fo, dep⟩ := top_factsD C
  obtain ⟨h, k, a, lo, hi, ph, ar, md, l⟩ := f
  simp only at p1 dep
  subst p1
  obtain ⟨h1, -, -, -⟩ := fo.kid (by simp)
  simp only at h1
  have e : dstep v chg ⟨⟨h, k, a, lo, hi, 1, ar, md, l⟩ :: rest, st, ret, sc⟩ =
      ⟨newD (h - 1) (2 * k + 1) ar md hi :: ⟨h, k, a, lo, hi, 2, ar, md, ret⟩ :: rest, st, ret,
        sc⟩ := by
    simp [dstep]
  rw [e]
  have okk := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, -⟩ := FR
  have f6 := f6 (by simp)
  have f7 := f7 (by simp)
  simp only at f0 f1 f2 f3 f4 f5 f6 f7
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold phase1D
  mstep storeWordDeref_spec rC T3
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (v := BitVec.ofNat w 2) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w h) (by hread) (by hread)
  mstep subConstCell_spec (a := h) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep wordOpCells_spec (by hread) (by hread) evalAdd
  mstep addConstCell_spec (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w ar) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w md) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w hi) (by hread) (by hread)
  refine MemSpec.mono (pushD_spec (p := S + 9 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hread) (by hread) (by hread) (by hread) (by hread)
    (by hread) (by hread)) ?_
  rintro c m' ⟨rfl, dC', pC', FN, same⟩
  have e2 : k + k + 1 = 2 * k + 1 := by ring
  rw [e2] at FN
  refine ⟨cD, ⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, by omega, ?_, by omega⟩
  · refine R.dict.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    simp (disch := omega) only [same, cellUpdate_other]
  · simpa using dC'
  · simp only [List.length_cons]
    rw [show S + 9 * (rest.length + 1 + 1) = S + 9 * (rest.length + 1) + 9 by ring]
    exact pC'
  · hrd [same]
  · refine ⟨by simpa using FN, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · hrd [same]
    · refine SR.congr (by omega) fun i fi li ui ↦ ?_
      simp (disch := omega) only [same, cellUpdate_other]
  · intro i fi hi
    unfold WrDT at hi
    simp (disch := omega) only [same, cellUpdate_other]

set_option maxHeartbeats 8000000 in

public theorem phase2D_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} {f : DFrm} {rest : List DFrm} {st : PState} {ret sc cD cC : ℕ}
    (R : DMRep L W S m ⟨f :: rest, st, ret, sc⟩ cD cC) (C : DCfgOK H len ⟨f :: rest, st, ret, sc⟩)
    (p2 : f.ph = 2) (T3 : Holds m (W + 3) (S + 9 * rest.length)) (capD : cD + 4 * L.b ≤ L.capD)
    (capI : st.fresh + 1 < L.capI) :
    MemSpec (phase2D W L) m (DStepPost L W S m (dstep v chg ⟨f :: rest, st, ret, sc⟩) cD cC
      (4 * L.b) (S + 9 * rest.length) (348 * L.b + 173)) := by
  obtain ⟨fo, dep⟩ := top_factsD C
  have hr := C.ret
  obtain ⟨h, k, a, lo, hi, ph, ar, md, l⟩ := f
  simp only [DRetOK] at p2 dep hr
  subst p2
  obtain ⟨h1, -, -, -⟩ := fo.kid (by simp)
  simp only at h1
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have e : dstep v chg ⟨⟨h' + 1, k, a, lo, hi, 2, ar, md, l⟩ :: rest, st, ret, sc⟩ =
      ⟨rest, (internPair (h' + 1) k l ret st).2, (internPair (h' + 1) k l ret st).1, sc⟩ := by
    simp [dstep]
  rw [e]
  obtain ⟨x, hx⟩ := fo.left rfl
  obtain ⟨y, hy⟩ := hr.2 rfl
  simp only [Nat.add_sub_cancel] at hx hy
  have okk := lay.ok
  have pf := pow_fit okk
  have hl : l < 2 ^ L.b := repOK_lt okk R.dict ⟨x, hx⟩
  have hrt : ret < 2 ^ L.b := repOK_lt okk R.dict ⟨y, hy⟩
  have hhb : h' + 1 < 2 ^ L.b :=
    lt_of_le_of_lt (fo.node.1.trans lay.hb) Nat.lt_two_pow_self
  have hkb : k < 2 ^ L.b :=
    lt_of_lt_of_le fo.node.2 (Nat.pow_le_pow_right (by norm_num) (by have := lay.hb; omega))
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  obtain ⟨FR, SR⟩ := R.stk
  obtain ⟨f0, f1, -, -, -, -, -, -, f8⟩ := FR
  have f8 := f8 rfl
  simp only at f0 f1 f8
  have dC := R.depth
  have pC := R.ptr
  have rC := R.ret
  simp only [List.length_cons] at dC pC
  unfold phase2D
  mstep derefWordCell_spec (v := BitVec.ofNat w (h' + 1)) T3 (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w k) (by hread) (by hread)
  mstep derefWordCell_spec (v := BitVec.ofNat w l) (by hread) (by hread)
  mstep copyWordCell_spec (v := BitVec.ofNat w ret) (by hread)
  refine MemSpec.bind (internPair38_spec (h := h' + 1) (k := k) (l := l) (r := ret) okk
    (R.dict.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other])
    ⟨hhb, hkb, hl, hrt⟩ capD capI (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c1 m2 ⟨cD', oC, R2, lo', hi', s1, s2, s3, s4, s5, hc1⟩
  have hcD' := R2.capD
  have oi := intern_onlyD (W := W) (S := S) (T := S + 9 * rest.length) okk (by omega) capI hcD'
    s1 s2 s3 s4 s5
  have sl : ∀ i, i < 2 ^ w → i < L.X → m2 (BitVec.ofNat w i) = _ :=
    fun i fi hi ↦ s1 i fi (Nat.zero_le _) hi
  have so : ∀ i, i < 2 ^ w → L.X + 3 ≤ i → i < L.Cd + 4 → m2 (BitVec.ofNat w i) = _ :=
    fun i fi h1 h2 ↦ s2 i fi h1 h2
  mstep copyWordCell_spec oC
  refine MemSpec.mono (popD_spec (p := S + 9 * (rest.length + 1)) (d := rest.length + 1)
    (by omega) (by omega) (by omega) (by hrd [sl]) (by hrd [sl])) ?_
  rintro c m' ⟨rfl, dC', pC', same⟩
  refine ⟨cD', ⟨?_, ?_, ?_, ?_, ?_⟩, lo', hi', ?_, by omega⟩
  · refine R2.congr okk fun i fi ho ↦ ?_
    unfold Owned38 at ho
    simp (disch := omega) only [same, cellUpdate_other]
  · simpa using dC'
  · rw [show S + 9 * rest.length = S + 9 * (rest.length + 1) - 9 by omega]; exact pC'
  · hrd [same]
  · refine SR.congr (by omega) fun i fi li ui ↦ ?_
    simp (disch := omega) only [same, cellUpdate_other, sl]
  · refine Only.trans ?_ (oi.trans ?_)
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
        first | (unfold WrDT; omega) | omega
    · intro i fi hi
      unfold WrDT at hi
      simp (disch := omega) only [same, cellUpdate_other]

end Phase12

@[expose] public def BodyPostD {w : ℕ} (L : DictLayout38) (W S : ℕ) (m : Mem w) (g : DCfg)
    (sc₀ cD cC : ℕ) : ℕ → Mem w → Prop := fun c m' ↦ ∃ cD',
  DMRep L W S m' g cD' cC ∧ cD ≤ cD' ∧ cD' ≤ cD + 4 * L.b ∧ Only (WrD38 L W) m m' ∧
    c + 4 ≤ 348 * L.b + 300 + 40 * (g.sc - sc₀)

section Body
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

theorem DStepPost.body {m₀ m m' : Mem w} {g : DCfg} {sc₀ cD cC dD T B c c' : ℕ}
    (lay : DLay38 w L W S H V G len) (hT : W ≤ T) (o : Only (WrDT L W S T) m₀ m)
    (h : DStepPost L W S m g cD cC dD T B c m') (hD : dD ≤ 4 * L.b)
    (hB : c ≤ B → c' + 4 ≤ 348 * L.b + 300 + 40 * (g.sc - sc₀)) :
    BodyPostD L W S m₀ g sc₀ cD cC c' m' := by
  obtain ⟨cD', R, h1, h2, o', hc⟩ := h
  have := lay.sk
  exact ⟨cD', R, h1, by omega, (o.trans o').mono fun i hi ↦ wrDT_wr (by omega) hT hi, hB hc⟩

set_option maxHeartbeats 4000000 in

public theorem bodyD_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ x ∈ chg, x < 2 ^ H)
    {g : DCfg} {cD cC : ℕ} (R : DMRep L W S m g cD cC) (C : DCfgOK H len g) (ne : g.stk ≠ [])
    (capD : cD + 4 * L.b ≤ L.capD) (capI : g.st.fresh + 1 < L.capI) :
    MemSpec (bodyD W L V G) m (BodyPostD L W S m (dstep v chg g) g.sc cD cC) := by
  obtain ⟨stk, st, ret, sc⟩ := g
  cases stk with
  | nil => exact absurd rfl ne
  | cons f rest =>
  obtain ⟨fo, dep⟩ := top_factsD C
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  have hX : S + 9 * (f :: rest).length ≤ L.X := by simp only [List.length_cons]; omega
  have fph := fo.ph
  have f5 := R.stk.1.ph
  have pC := R.ptr
  simp only [List.length_cons] at pC
  simp only at capI ⊢
  unfold bodyD
  mstep subConstCell_spec pC
  have T3 : Holds (cellUpdate m (W + 3) (.word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9))))
      (W + 3) (S + 9 * rest.length) := by
    rw [show S + 9 * rest.length = S + 9 * (rest.length + 1) - 9 by omega]; hread
  mstep derefWordCell_spec (v := BitVec.ofNat w f.ph) T3 (by hread)
  have M1 := (R.upd (x := .word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9))) okk hX
    (a := W + 3) (by omega) (by omega)).upd (x := .word (BitVec.ofNat w f.ph)) okk hX
    (a := W + 9) (by omega) (by omega)
  have t3 : Holds (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9)))) (W + 9)
      (.word (BitVec.ofNat w f.ph))) (W + 3) (S + 9 * rest.length) := by hread
  have o0 := ((Only.refl (WrDT L W S (S + 9 * rest.length)) m).upd
    (v := .word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9))) (a := W + 3)
    (by unfold WrDT; omega) (by omega)).upd (v := .word (BitVec.ofNat w f.ph)) (a := W + 9)
    (by unfold WrDT; omega) (by omega)
  have vC1 := fun i hi ↦ by have := vC i hi; show Holds (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9)))) (W + 9)
      (.word (BitVec.ofNat w f.ph))) (V + i) (if v i then 1 else 0); hread
  have gC1 := fun j hj ↦ by have := gC j hj; show Holds (cellUpdate (cellUpdate m (W + 3)
      (.word (BitVec.ofNat w (S + 9 * (rest.length + 1) - 9)))) (W + 9)
      (.word (BitVec.ofNat w f.ph))) (G + j) (gAt chg j); hread
  by_cases p0 : f.ph = 0
  · refine MemSpec.iteCell_zero (by rw [p0]; hread) ?_ (by omega)
    refine MemSpec.mono (phase0D_spec lay' vC1 gC1 gB M1 C p0 t3) ?_
    intro c m' hp
    exact hp.body lay' (by omega) o0 (Nat.zero_le _) (by omega)
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w f.ph) (by hread)
      (ofNat_word_ne_zero (Nat.pos_of_ne_zero p0) (by omega)) ?_ (by omega)
    mstep subConstCell_spec (a := f.ph) (by hread)
    have M2 := M1.upd (x := .word (BitVec.ofNat w (f.ph - 1))) okk hX (a := W + 9) (by omega)
      (by omega)
    have o0' := o0.upd (v := .word (BitVec.ofNat w (f.ph - 1))) (a := W + 9)
      (by unfold WrDT; omega) (by omega)
    by_cases p1 : f.ph = 1
    · refine MemSpec.iteCell_zero (by rw [p1]; hread) ?_ (by omega)
      refine MemSpec.mono (phase1D_spec (v := v) (chg := chg) lay' M2 C p1 (by hread)) ?_
      intro c m' hp
      exact hp.body lay' (by omega) o0' (by omega) (by omega)
    · have p2 : f.ph = 2 := by omega
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w (f.ph - 1)) (by hread)
        (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      refine MemSpec.mono (phase2D_spec (v := v) (chg := chg) lay' M2 C p2 (by hread) capD
        capI) ?_
      intro c m' hp
      exact hp.body lay' (by omega) o0' le_rfl (by omega)

end Body

section Loop
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

theorem diterate_nil (v : ℕ → Bool) (chg : List ℕ) (n : ℕ) (st : PState) (ret sc : ℕ) :
    (dstep v chg)^[n] ⟨[], st, ret, sc⟩ = ⟨[], st, ret, sc⟩ :=
  Function.iterate_fixed (dstep_nil v chg st ret sc) n

@[expose] public def LoopInvD {w : ℕ} (L : DictLayout38) (W S H len : ℕ) (v : ℕ → Bool)
    (chg : List ℕ) (m₀ : Mem w) (gfin : DCfg) (N cD₀ fr₀ cC : ℕ) (q : DCfg × ℕ) (m : Mem w) :
    Prop :=
  ∃ cD, DMRep L W S m q.1 cD cC ∧ DCfgOK H len q.1 ∧ (dstep v chg)^[q.2] q.1 = gfin ∧ q.2 ≤ N ∧
    cD₀ ≤ cD ∧ cD + 4 * L.b * q.2 ≤ cD₀ + 4 * L.b * N ∧ q.1.st.fresh + q.2 ≤ fr₀ + N ∧
    Only (WrD38 L W) m₀ m

theorem dcfg_depth {g : DCfg} (C : DCfgOK H len g) : g.stk.length ≤ H + 1 := by
  obtain ⟨stk, st, ret, sc⟩ := g
  cases stk with
  | nil => simp
  | cons f rest =>
    have := (top_factsD C).2
    simp only [List.length_cons]
    omega

set_option maxHeartbeats 1000000 in

public theorem loopD_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j)) (gB : ∀ x ∈ chg, x < 2 ^ H)
    {g₀ gfin : DCfg} {N cD cC : ℕ}
    (R : DMRep L W S m g₀ cD cC) (C : DCfgOK H len g₀) (run : (dstep v chg)^[N] g₀ = gfin)
    (fin : gfin.stk = []) (capD : cD + 4 * L.b * N ≤ L.capD)
    (capI : g₀.st.fresh + N < L.capI) :
    MemSpec (whileCell W (bodyD W L V G)) m fun c m' ↦ ∃ cD',
      DMRep L W S m' gfin cD' cC ∧ cD ≤ cD' ∧ cD' ≤ cD + 4 * L.b * N ∧ Only (WrD38 L W) m m' ∧
      c ≤ (348 * L.b + 300) * N + 40 * (gfin.sc - g₀.sc) + 3 := by
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb, vb, gb⟩ := lay
  have bH : H + 1 < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b); omega
  have s0 : g₀.sc ≤ gfin.sc := run ▸ diterate_sc v chg N g₀
  refine MemSpec.mono (MemSpec.whileCell (G := DCfg × ℕ)
    (LoopInvD L W S H len v chg m gfin N cD g₀.st.fresh cC) (fun q ↦ q.2)
    (fun q ↦ (348 * L.b + 300) * q.2 + 40 * (gfin.sc - q.1.sc)) (by omega) ?_ ?_ (g := (g₀, N))
    ⟨cD, R, C, run, le_rfl, le_rfl, le_rfl, le_rfl, Only.refl _ _⟩) ?_
  · rintro q m' ⟨_, R', -⟩
    exact ⟨_, R'.depth⟩
  · rintro ⟨g, n⟩ m' x ⟨cD', R', C', run', hn, h1, h2, h5, o⟩ hv hz
    simp only at run' hn h2 h5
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
    have e3 : (348 * L.b + 300) * (n' + 1) = (348 * L.b + 300) * n' + (348 * L.b + 300) := by
      ring
    rw [e1] at h2
    have run2 : (dstep v chg)^[n'] (dstep v chg g) = gfin := by
      rw [← Function.iterate_succ_apply]; exact run'
    have sc1 : (dstep v chg g).sc ≤ gfin.sc := run2 ▸ diterate_sc v chg n' _
    have sc2 := (dstep_mono v chg g).2.2
    have fr := dstep_mono v chg g
    have vC' : ∀ i < 2 ^ H, Holds m' (V + i) (if v i then 1 else 0) := fun i hi ↦
      (o (V + i) (by omega) (by unfold WrD38; omega)).trans (vC i hi)
    have gC' : ∀ j < len, Holds m' (G + j) (gAt chg j) := fun j hj ↦
      (o (G + j) (by omega) (by unfold WrD38; omega)).trans (gC j hj)
    refine MemSpec.mono (bodyD_spec lay' vC' gC' gB R' C' ne (by omega) (by simp only; omega)) ?_
    rintro c m'' ⟨cD'', R'', g1, g2, o', hc⟩
    refine ⟨(dstep v chg g, n'), ⟨cD'', R'', dcfgOK_step v chg C', run2, by simp only; omega,
      by omega, ?_, ?_, o.trans o'⟩, by simp only; omega, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only at hc ⊢
      rw [e3]
      have e5 : gfin.sc - g.sc = (gfin.sc - (dstep v chg g).sc) + ((dstep v chg g).sc - g.sc) := by
        omega
      rw [e5, Nat.mul_add]
      omega
  · rintro c m' ⟨⟨g, n⟩, ⟨cD', R', C', run', hn, h1, h2, h5, o⟩, hz, hc⟩
    simp only at run' hn h2 hc
    have ge : g = gfin := by
      obtain ⟨stk, st, ret, sc⟩ := g
      cases stk with
      | nil => rw [diterate_nil] at run'; exact run'
      | cons f rest =>
        exfalso
        have d := R'.depth
        have dl := dcfg_depth C'
        simp only [List.length_cons] at d dl
        rw [d] at hz
        exact ofNat_word_ne_zero (Nat.succ_pos _) (by omega) (Value.word.inj (Option.some.inj hz))
    subst ge
    have e4 : 4 * L.b * n ≥ 0 := Nat.zero_le _
    have e7 : (348 * L.b + 300) * n ≤ (348 * L.b + 300) * N := Nat.mul_le_mul_left _ hn
    exact ⟨cD', R', h1, by omega, o, by omega⟩

end Loop

section Main
variable {w : ℕ} {L : DictLayout38} {W S H V G len : ℕ}

set_option maxHeartbeats 2000000 in

public theorem internD38_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {chg : List ℕ} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (wf : WF st.dict st.fresh) {h k a lo hi : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h))
    {x : List Bool} (ha : Rep st.dict h k a x)
    (hs : chg.Pairwise (· ≤ ·)) (hlen : chg.length = len) (hR : RangeOK chg h k lo hi)
    (gB : ∀ y ∈ chg, y < 2 ^ H)
    (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j))
    (capD : cD + 12 * L.b * (internD v chg h k a st).cnt ≤ L.capD)
    (capI : st.fresh + 3 * (internD v chg h k a st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) lo) (c8 : Holds m (W + 8) hi) :
    MemSpec (internD38 L W S V G) m fun c m' ↦ ∃ cD',
      Holds m' (W + 2) (internD v chg h k a st).out ∧
      DictRep38 L m' (internD v chg h k a st).st cD' cC ∧
      cD ≤ cD' ∧ cD' ≤ cD + 12 * L.b * (internD v chg h k a st).cnt ∧ Only (WrD38 L W) m m' ∧
      c ≤ (1044 * L.b + 900) * (internD v chg h k a st).cnt + 40 * (h * (hi - lo)) + 69 := by
  obtain ⟨N, sN, hN, hsN, run⟩ := dstep_run v chg hs h k a lo hi st [] 0 0 hR
  set cnt := (internD v chg h k a st).cnt with hcnt
  have okk := lay.ok
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb', vb, gb⟩ := lay
  have e1 : 4 * L.b * N ≤ 12 * L.b * cnt := by
    have := Nat.mul_le_mul_left (4 * L.b) hN
    rw [show 4 * L.b * (3 * cnt) = 12 * L.b * cnt by ring] at this; exact this
  have e3 : (348 * L.b + 300) * N ≤ (1044 * L.b + 900) * cnt := by
    have := Nat.mul_le_mul_left (348 * L.b + 300) hN
    rw [show (348 * L.b + 300) * (3 * cnt) = (1044 * L.b + 900) * cnt by ring] at this
    exact this
  have hrng := hR
  obtain ⟨r1, r2, -⟩ := hrng
  unfold internD38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec (k := S)
  refine MemSpec.bind (pushD_spec (p := S) (d := 0) (h := h) (k := k) (a := a) (lo := lo) (hi := hi)
    (by omega) (by omega) (by omega) (by hread) (by hread) (by hread) (by hread) (by hread)
    (by hread) (by hread)) ?_
  rintro c1 m1 ⟨rfl, dC, pC, FN, same⟩
  have M1 : DMRep L W S m1 ⟨[newD h k a lo hi], st, 0, 0⟩ cD cC :=
    { dict := rep.congr okk fun i fi ho ↦ by
        unfold Owned38 at ho; simp (disch := omega) only [same, cellUpdate_other]
      depth := by simpa using dC
      ptr := by simpa using pC
      ret := by hrd [same]
      stk := ⟨by simpa using FN, trivial⟩ }
  have C1 : DCfgOK H len ⟨[newD h k a lo hi], st, 0, 0⟩ :=
    { wf := wf
      frames := fun f hf ↦ by
        simp only [List.mem_singleton] at hf
        subst hf
        exact ⟨hn, ⟨x, ha⟩, ⟨r1, by simp only [newD]; omega⟩, by simp [newD],
          fun h ↦ absurd rfl h, fun h ↦ absurd h (by simp [newD])⟩
      chain := trivial
      ret := ⟨fun h ↦ absurd h (by simp [newD]), fun h ↦ absurd h (by simp [newD])⟩ }
  have vC1 : ∀ i < 2 ^ H, Holds m1 (V + i) (if v i then 1 else 0) := fun i hi ↦ by
    have := vC i hi; hrd [same]
  have gC1 : ∀ j < len, Holds m1 (G + j) (gAt chg j) := fun j hj ↦ by
    have := gC j hj; hrd [same]
  refine MemSpec.mono (loopD_spec lay' vC1 gC1 gB M1 C1 run rfl (by omega)
    (by simp only; omega)) ?_
  rintro c m' ⟨cD', R', h1, h2, o, hc⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hc
  have e4 : 40 * sN ≤ 40 * (h * (hi - lo)) := Nat.mul_le_mul_left _ hsN
  refine ⟨cD', R'.ret, R'.dict, h1, by omega, Only.trans ?_ o, by omega⟩
  intro i fi hi
  unfold WrD38 at hi
  simp (disch := omega) only [same, cellUpdate_other]

public theorem internD38_realFree (L : DictLayout38) (W S V G : ℕ) :
    (internD38 L W S V G).RealFree = true := rfl

public theorem internCol38_realFree (L : DictLayout38) (W S V G H : ℕ) :
    (internCol38 L W S V G H).RealFree = true := rfl

public theorem internD38_safe (U : Catalogue w) (lay : DLay38 w L W S H V G len) {m : Mem w}
    {v : ℕ → Bool} {chg : List ℕ} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (wf : WF st.dict st.fresh) {h k a lo hi : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h))
    {x : List Bool} (ha : Rep st.dict h k a x)
    (hs : chg.Pairwise (· ≤ ·)) (hlen : chg.length = len) (hR : RangeOK chg h k lo hi)
    (gB : ∀ y ∈ chg, y < 2 ^ H)
    (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j))
    (capD : cD + 12 * L.b * (internD v chg h k a st).cnt ≤ L.capD)
    (capI : st.fresh + 3 * (internD v chg h k a st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) lo) (c8 : Holds m (W + 8) hi) : SafeAtG U (internD38 L W S V G) m :=
  SafeAtG.of_realFree_memSpec (internD38_realFree L W S V G)
    (internD38_spec lay rep wf hn ha hs hlen hR gB vC gC capD capI c4 c5 c6 c7 c8)

theorem chgRows_mem {H : ℕ} {u v : ℕ → Bool} {y : ℕ} (hy : y ∈ chgRows H u v) : y < 2 ^ H := by
  simp only [chgRows, List.mem_filter, List.mem_range'_1] at hy
  omega

theorem chgRows_sorted (H : ℕ) (u v : ℕ → Bool) : (chgRows H u v).Pairwise (· < ·) :=
  (List.pairwise_lt_range' (s := 0) (n := 2 ^ H)).filter _

public theorem rangeOK_root {chg : List ℕ} {H : ℕ} (gB : ∀ y ∈ chg, y < 2 ^ H) :
    RangeOK chg H 0 0 chg.length := by
  refine ⟨Nat.zero_le _, le_rfl, fun j hj ↦ ?_⟩
  have := gB _ (List.getElem_mem hj)
  rw [gAt_eq hj]
  simp only [inBlk, Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
  omega

set_option maxHeartbeats 2000000 in

public theorem internCol38_spec (lay : DLay38 w L W S H V G len) {m : Mem w} {v : ℕ → Bool}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (wf : WF st.dict st.fresh)
    (hlen : (chgRows H (fun _ ↦ false) v).length = len)
    (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt (chgRows H (fun _ ↦ false) v) j))
    (capD : cD + 12 * L.b * (internCol H v st).cnt ≤ L.capD)
    (capI : st.fresh + 3 * (internCol H v st).cnt < L.capI)
    (c8 : Holds m (W + 8) len) :
    MemSpec (internCol38 L W S V G H) m fun c m' ↦ ∃ cD',
      Holds m' (W + 2) (internCol H v st).out ∧ DictRep38 L m' (internCol H v st).st cD' cC ∧
      cD ≤ cD' ∧ cD' ≤ cD + 12 * L.b * (internCol H v st).cnt ∧ Only (WrD38 L W) m m' ∧
      c ≤ (1044 * L.b + 900) * (internCol H v st).cnt + 40 * (H * len) + 81 := by
  have okk := lay.ok
  have lay' := lay
  have hHb : H < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := L.b); have := pow_fit okk; have := lay.hb; omega
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, hb', vb, gb⟩ := lay
  have gB : ∀ y ∈ chgRows H (fun _ ↦ false) v, y < 2 ^ H := fun y hy ↦ chgRows_mem hy
  have hR := rangeOK_root gB
  rw [hlen] at hR
  have e : internCol H v st = internD v (chgRows H (fun _ ↦ false) v) H 0 0 st := rfl
  rw [e] at capD capI ⊢
  unfold internCol38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.mono (internD38_spec lay' (rep.congr okk fun i fi ho ↦ by
      unfold Owned38 at ho; simp (disch := omega) only [cellUpdate_other]) wf
    (h := H) (k := 0) (a := 0) (lo := 0) (hi := len) ⟨le_rfl, by simp⟩ (rep_zero _ H 0)
    ((chgRows_sorted H _ v).imp le_of_lt) hlen hR gB (fun i hi ↦ by have := vC i hi; hread)
    (fun j hj ↦ by have := gC j hj; hread) capD capI (by hread) (by hread) (by hread)
    (by hread) (by hread)) ?_
  rintro c m' ⟨cD', h1, h2, h3, h4, o, hc⟩
  refine ⟨cD', h1, h2, h3, h4, Only.trans ?_ o, by rw [Nat.sub_zero] at hc; omega⟩
  refine Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
    first | (unfold WrD38; omega) | omega

public theorem internD38_sem (lay : DLay38 w L W S H V G len) {m : Mem w} {v u : ℕ → Bool}
    {chg : List ℕ} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (wf : WF st.dict st.fresh) {h k a lo hi : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h))
    (ha : Rep st.dict h k a (blk u h k))
    (hchg : ∀ j < 2 ^ h, v (k * 2 ^ h + j) ≠ u (k * 2 ^ h + j) → k * 2 ^ h + j ∈ chg)
    (hs : chg.Pairwise (· ≤ ·)) (hlen : chg.length = len) (hR : RangeOK chg h k lo hi)
    (gB : ∀ y ∈ chg, y < 2 ^ H)
    (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt chg j))
    (capD : cD + 12 * L.b * (internD v chg h k a st).cnt ≤ L.capD)
    (capI : st.fresh + 3 * (internD v chg h k a st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) lo) (c8 : Holds m (W + 8) hi) :
    MemSpec (internD38 L W S V G) m fun _ m' ↦ ∃ cD', ∃ st' : PState, ∃ o : ℕ,
      Holds m' (W + 2) o ∧ DictRep38 L m' st' cD' cC ∧ WF st'.dict st'.fresh ∧
      Ext st st' ∧ st'.cache = st.cache ∧ Rep st'.dict h k o (blk v h k) := by
  obtain ⟨s1, s2, s3, s4, -, -⟩ := internD_spec v u chg h k a st wf ha hchg
  refine MemSpec.mono (internD38_spec lay rep wf hn ha hs hlen hR gB vC gC capD capI c4 c5 c6 c7
    c8) ?_
  rintro c m' ⟨cD', out, R', -⟩
  exact ⟨cD', _, _, out, R', s1, s2, s3, s4⟩

public theorem internCol38_safe (U : Catalogue w) (lay : DLay38 w L W S H V G len) {m : Mem w}
    {v : ℕ → Bool} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC)
    (wf : WF st.dict st.fresh) (hlen : (chgRows H (fun _ ↦ false) v).length = len)
    (vC : ∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0))
    (gC : ∀ j < len, Holds m (G + j) (gAt (chgRows H (fun _ ↦ false) v) j))
    (capD : cD + 12 * L.b * (internCol H v st).cnt ≤ L.capD)
    (capI : st.fresh + 3 * (internCol H v st).cnt < L.capI)
    (c8 : Holds m (W + 8) len) : SafeAtG U (internCol38 L W S V G H) m :=
  SafeAtG.of_realFree_memSpec (internCol38_realFree L W S V G H)
    (internCol38_spec lay rep wf hlen vC gC capD capI c8)

end Main

@[expose] public def idL : DictLayout38 :=
  { b := 4, X := 36, Cd := 44, Cc := 61, Bd := 78, capD := 300, Bc := 1278, capC := 1,
    inv := 1282, capI := 16 }

public theorem idL_lay {w : ℕ} (hw : 12 ≤ w) : DLay38 w idL 3 18 1 0 2 1 := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  exact ⟨⟨by simp [idL], by simp [idL], by simp [idL], by simp [idL],
    by simp [idL], by simp [idL]; omega, by simp [idL]; omega, by simp [idL]⟩,
    by omega, by simp [idL], by simp [idL], by norm_num, by norm_num⟩

@[expose] public def dv1 : ℕ → Bool := fun i ↦ i == 0
@[expose] public def dv2 : ℕ → Bool := fun i ↦ decide (i < 2)

@[expose] public def idFin : PState := ⟨[⟨1, 0, 1, 1, 2⟩, ⟨1, 0, 1, 0, 1⟩], [], 3⟩

public theorem demo_chg1 : chgRows 1 (fun _ ↦ false) dv1 = [0] := rfl
public theorem demo_col : internCol 1 dv1 PState.empty = ⟨1, demoSt1, 3⟩ := rfl
public theorem demo_D : internD dv2 [1] 1 0 1 demoSt1 = ⟨2, idFin, 3⟩ := rfl

@[expose] public def internDemo : Stmt :=
  .seq (dictInit38 idL)
  (.seq (storeConstCell 1 0)
  (.seq (storeConstCell 0 1)
  (.seq (storeConstCell 0 2)
  (.seq (storeConstCell 1 11)
  (.seq (internCol38 idL 3 18 0 2 1)
  (.seq (storeConstCell 1 1)
  (.seq (storeConstCell 1 2)
  (.seq (storeConstCell 1 7)
  (.seq (storeConstCell 0 8)
  (.seq (copyWordCell 5 9)
  (.seq (storeConstCell 0 10)
  (.seq (storeConstCell 1 11) (internD38 idL 3 18 0 2)))))))))))))

local macro "dn" : tactic => `(tactic| first
  | omega
  | (simp [idL, PState.empty, demoSt1, InRange] <;> omega)
  | simp [idL, PState.empty, demoSt1, InRange])

set_option maxHeartbeats 4000000 in

public theorem internDemo_spec {w : ℕ} (hw : 12 ≤ w) (m : Mem w) :
    MemSpec internDemo m fun _ m' ↦ Holds m' 5 2 ∧ ∃ cD, DictRep38 idL m' idFin cD 1 := by
  have big : 4096 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 12 ≤ 2 ^ w)
  have lay := idL_lay hw
  have ok := lay.ok
  unfold internDemo
  refine MemSpec.bind (dictInit38_spec ok (by dn) (by dn) (by dn)) ?_
  rintro c0 m0 ⟨R0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (internCol38_spec (v := dv1) lay (R0.congr ok fun i fi ho ↦ by
      simp only [Owned38, idL] at ho
      rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other])
    (PState.empty_good []).wf (by rw [demo_chg1]; rfl)
    (fun i hi ↦ by
      interval_cases i
      · show Holds _ 0 1; hread
      · show Holds _ 1 0; hread)
    (fun j hj ↦ by
      interval_cases j
      rw [demo_chg1]; show Holds _ 2 0; hread)
    (by rw [demo_col]; simp only [idL]; omega)
    (by rw [demo_col]; simp only [idL, PState.empty]; omega)
    (by show Holds _ 11 1; hread)) ?_
  rintro c1 m1 ⟨cD1, out1, R1, -, hi1, o1, -⟩
  rw [demo_col] at out1 R1 hi1
  have hi1' : cD1 ≤ 145 := by simpa [idL] using hi1
  have out1' : Holds m1 5 1 := out1
  have v0 : Holds m1 0 1 := (o1 0 (by omega) (by unfold WrD38; simp [idL])).trans (by hread)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (v := BitVec.ofNat w 1) (by hread)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  have ha : Rep demoSt1.dict 1 0 1 ([true] ++ [false]) :=
    .node 0 0 ⟨1, 0, 1, 0, 1⟩ [true] [false] (by simp [demoSt1]) rfl rfl (.leaf1 _) (.leaf0 _)
  have hR : RangeOK [1] 1 0 0 1 := by
    refine ⟨by omega, by simp, fun j hj ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    decide
  refine MemSpec.mono (internD38_spec (v := dv2) (chg := [1]) lay (R1.congr ok fun i fi ho ↦ by
      simp only [Owned38, idL] at ho
      rcases ho with rfl | rfl | rfl | hb <;> simp (disch := omega) only [cellUpdate_other])
    demo_wf (h := 1) (k := 0) (a := 1) (lo := 0) (hi := 1) (by decide) ha (by simp) rfl hR
    (by simp) (fun i hi ↦ by
      interval_cases i
      · show Holds _ 0 1; hread
      · show Holds _ 1 1; hread)
    (fun j hj ↦ by
      interval_cases j
      show Holds _ 2 1; hread)
    (by rw [demo_D]; simp only [idL]; omega) (by rw [demo_D]; simp only [idL, demoSt1]; omega)
    (by show Holds _ 7 1; hread) (by show Holds _ 8 0; hread) (by show Holds _ 9 1; hread)
    (by show Holds _ 10 0; hread) (by show Holds _ 11 1; hread)) ?_
  rintro c m' ⟨cD', out, R', -⟩
  rw [demo_D] at out R'
  exact ⟨out, cD', R'⟩

#print axioms dstep_run
#print axioms range_split
#print axioms any_iff_range
#print axioms dcfgOK_step
#print axioms scanD_spec
#print axioms phase0D_spec
#print axioms phase1D_spec
#print axioms phase2D_spec
#print axioms bodyD_spec
#print axioms loopD_spec
#print axioms internD38_spec
#print axioms internD38_safe
#print axioms internCol38_spec
#print axioms internCol38_safe
#print axioms internD38_sem
#print axioms internDemo_spec

end BeyondImp038InternMachine
