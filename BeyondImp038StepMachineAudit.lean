module

public import BeyondImp038NsLayoutAudit
public import BeyondImp038InternMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038StepMachine
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena
  BeyondImp038NsLayout

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

@[expose] public def supp38 (H : ℕ) (v : ℕ → Bool) : ℕ := (chgRows H (fun _ ↦ false) v).length

@[expose] public def stepCnt38 (H : ℕ) (st : PState) (c : Call) : ℕ :=
  (internCol H c.v st).cnt + (internCol H c.w (internCol H c.v st).st).cnt + (step H st c).cnt

@[expose] public def stepCost38 (b H cV cW : ℕ) (st : PState) (c : Call) : ℕ :=
  cV + cW + (1044 * b + 900) * ((internCol H c.v st).cnt +
    (internCol H c.w (internCol H c.v st).st).cnt) +
    40 * (H * (supp38 H c.v + supp38 H c.w)) + (2100 * b + 960) * (step H st c).cnt + 242

@[expose] public def runCnt38 (H : ℕ) : List Call → PState → ℕ
  | [], _ => 0
  | c :: cs, st => stepCnt38 H st c + runCnt38 H cs (step H st c).st

@[expose] public def runCost38 (b H cL : ℕ) : List Call → PState → ℕ
  | [], _ => 0
  | c :: cs, st => stepCost38 b H cL cL st c + runCost38 b H cL cs (step H st c).st

@[expose] public def suppSum38 (H : ℕ) : List Call → ℕ
  | [] => 0
  | c :: cs => supp38 H c.v + supp38 H c.w + suppSum38 H cs

public theorem supp38_le (H : ℕ) (v : ℕ → Bool) : supp38 H v ≤ 2 ^ H := by
  unfold supp38 chgRows
  exact (List.length_filter_le _ _).trans (by simp)

theorem internPair_fresh_le' (h k l r : ℕ) (st : PState) :
    (internPair h k l r st).2.fresh ≤ st.fresh + 1 := by
  unfold internPair
  split_ifs
  · simp
  · cases dLook h k l r st.dict <;> simp

public theorem internD_fresh_le (v : ℕ → Bool) (chg : List ℕ) : ∀ (h k a : ℕ) (st : PState),
    (internD v chg h k a st).st.fresh ≤ st.fresh + (internD v chg h k a st).cnt
  | 0, k, a, st => by
    simp only [internD]
    split <;> simp
  | h + 1, k, a, st => by
    simp only [internD]
    split
    · have i0 := internD_fresh_le v chg h (2 * k) (kids st.dict (h + 1) k a).1 st
      have i1 := internD_fresh_le v chg h (2 * k + 1) (kids st.dict (h + 1) k a).2
        (internD v chg h (2 * k) (kids st.dict (h + 1) k a).1 st).st
      have ip := internPair_fresh_le' (h + 1) k
        (internD v chg h (2 * k) (kids st.dict (h + 1) k a).1 st).out
        (internD v chg h (2 * k + 1) (kids st.dict (h + 1) k a).2
          (internD v chg h (2 * k) (kids st.dict (h + 1) k a).1 st).st).out
        (internD v chg h (2 * k + 1) (kids st.dict (h + 1) k a).2
          (internD v chg h (2 * k) (kids st.dict (h + 1) k a).1 st).st).st
      simp only
      omega
    · simp

public theorem internCol_fresh_le (H : ℕ) (v : ℕ → Bool) (st : PState) :
    (internCol H v st).st.fresh ≤ st.fresh + (internCol H v st).cnt :=
  internD_fresh_le v _ H 0 0 st

public theorem internCol_cnt_le (H : ℕ) (v : ℕ → Bool) (st : PState) (wf : WF st.dict st.fresh) :
    (internCol H v st).cnt ≤ 1 + 2 * H * supp38 H v := by
  have h0 : Rep st.dict H 0 0 (blk (fun _ => false) H 0) := by
    rw [blk_false]; exact rep_zero _ _ _
  have hchg : ∀ j < 2 ^ H, v (0 * 2 ^ H + j) ≠ false →
      0 * 2 ^ H + j ∈ chgRows H (fun _ => false) v := by
    intro j hj hne
    simp only [chgRows, List.mem_filter, List.mem_range'_1]
    simp_all
  obtain ⟨-, -, -, -, hc, -⟩ := internD_spec v (fun _ => false) _ H 0 0 st wf h0 hchg
  have h1 := List.countP_le_length (p := inBlk H 0) (l := chgRows H (fun _ => false) v)
  have h2 := Nat.mul_le_mul_left (2 * H) h1
  exact hc.trans (by unfold supp38; omega)

public theorem step_mid {P : List Call} {H : ℕ} {st : PState} (c : Call) (good : Good P st) :
    WF (internCol H c.v st).st.dict (internCol H c.v st).st.fresh ∧
    Good P (internCol H c.w (internCol H c.v st).st).st ∧
    Rep (internCol H c.w (internCol H c.v st).st).st.dict H 0 (internCol H c.v st).out
      (blk c.v H 0) ∧
    Rep (internCol H c.w (internCol H c.v st).st).st.dict H 0
      (internCol H c.w (internCol H c.v st).st).out (blk c.w H 0) := by
  have ia := internCol_spec H c.v st good.wf
  have ib := internCol_spec H c.w (internCol H c.v st).st ia.1
  have hcache : (internCol H c.w (internCol H c.v st).st).st.cache = st.cache :=
    ib.2.2.1.trans ia.2.2.1
  have hsub := (ia.2.1.trans ib.2.1).dict.subset
  refine ⟨ia.1, ⟨ib.1, by rw [hcache]; exact good.nd, ?_⟩, rep_mono ib.2.1.dict.subset ia.2.2.2,
    ib.2.2.2⟩
  rw [hcache]
  intro c' hc'
  obtain ⟨q, hq, h1, h2, h3⟩ := good.disc c' hc'
  exact ⟨q, hq, rep_mono hsub h1, rep_mono hsub h2, rep_mono hsub h3⟩

public theorem step_fresh_le (H : ℕ) (st : PState) (c : Call) :
    (step H st c).st.fresh ≤ st.fresh + stepCnt38 H st c := by
  have fA := internCol_fresh_le H c.v st
  have fB := internCol_fresh_le H c.w (internCol H c.v st).st
  have fO := orRec_fresh_le H 0 (internCol H c.v st).out
    (internCol H c.w (internCol H c.v st).st).out (internCol H c.w (internCol H c.v st).st).st
  have e : step H st c = orRec H 0 (internCol H c.v st).out
      (internCol H c.w (internCol H c.v st).st).out
      (internCol H c.w (internCol H c.v st).st).st := rfl
  unfold stepCnt38
  rw [e] at ⊢
  omega

public structure StepLay38 (w : ℕ) (L : DictLayout38) (V G W S H R : ℕ) : Prop where
  ok : L.OK w
  vg : V + 2 ^ H ≤ G
  gw : G + 2 ^ H ≤ W
  ws : W + 15 ≤ S
  sk : S + 9 * (H + 1) ≤ L.X
  hb : H ≤ L.b
  r1 : L.Cc + 17 ≤ R
  r2 : R + 1 < L.Bd

@[expose] public def LdWr38 (V W R i : ℕ) : Prop := (V ≤ i ∧ i < W + 15) ∨ i = R + 1

@[expose] public def MachWr38 (L : DictLayout38) (W R i : ℕ) : Prop := Wr38 L W i ∨ i = R

@[expose] public def StepWr38 (L : DictLayout38) (V R i : ℕ) : Prop :=
  Wr38 L V i ∨ i = R ∨ i = R + 1

@[expose] public def ColRep38 {w : ℕ} (m : Mem w) (V G H R : ℕ) (v : ℕ → Bool) : Prop :=
  (∀ i < 2 ^ H, Holds m (V + i) (if v i then 1 else 0)) ∧
  (∀ j < supp38 H v, Holds m (G + j) (gAt (chgRows H (fun _ ↦ false) v) j)) ∧
  Holds m (R + 1) (supp38 H v)

@[expose] public def LoadOK38 {w : ℕ} (ld : Stmt) (Src : Mem w → Prop) (V G W H R : ℕ)
    (u v : ℕ → Bool) (cost : ℕ) : Prop :=
  ∀ m, Src m → ColRep38 m V G H R u → MemSpec ld m fun k m' ↦
    ColRep38 m' V G H R v ∧ Holds m' (W + 8) (supp38 H v) ∧ Only (LdWr38 V W R) m m' ∧
      k ≤ cost

@[expose] public def LoadsOK38 {w : ℕ} (Src : Mem w → Prop) (V G W H R cL : ℕ) :
    (ℕ → Bool) → List Call → List (Stmt × Stmt) → Prop
  | _, [], [] => True
  | u, c :: cs, p :: ps => LoadOK38 p.1 Src V G W H R u c.v cL ∧
      LoadOK38 p.2 Src V G W H R c.v c.w cL ∧ LoadsOK38 Src V G W H R cL c.w cs ps
  | _, _, _ => False

section GLayout
variable {w : ℕ} {L : DictLayout38} {V G W S H R : ℕ}

public theorem StepLay38.orLay (lay : StepLay38 w L V G W S H R) : OrLay38 w L W S H :=
  ⟨lay.ok, by have := lay.ws; omega, by have := lay.sk; omega, lay.hb⟩

public theorem StepLay38.dLay (lay : StepLay38 w L V G W S H R) {len : ℕ} (hl : len ≤ 2 ^ H) :
    DLay38 w L W S H V G len :=
  ⟨lay.ok, lay.ws, lay.sk, lay.hb, by have := lay.vg; have := lay.gw; omega,
    by have := lay.gw; omega⟩

public theorem StepLay38.ldWr (lay : StepLay38 w L V G W S H R) {i : ℕ} (h : LdWr38 V W R i) :
    StepWr38 L V R i := by
  have := lay.ws; have := lay.sk
  unfold LdWr38 at h
  rcases h with h | h
  · exact Or.inl (Or.inl ⟨h.1, by omega⟩)
  · exact Or.inr (Or.inr h)

public theorem StepLay38.machWr (lay : StepLay38 w L V G W S H R) {i : ℕ} (h : MachWr38 L W R i) :
    StepWr38 L V R i := by
  have := Nat.two_pow_pos H
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, -⟩ := lay
  unfold MachWr38 Wr38 at h
  unfold StepWr38 Wr38
  omega

public theorem StepLay38.wrD_mach (lay : StepLay38 w L V G W S H R) {i : ℕ} (h : WrD38 L W i) :
    MachWr38 L W R i := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := lay
  unfold WrD38 at h
  unfold MachWr38 Wr38
  omega

public theorem StepLay38.r_free (lay : StepLay38 w L V G W S H R) :
    R + 1 < 2 ^ w ∧ ¬ Owned38 L R ∧ ¬ LdWr38 V W R R ∧ ¬ WrD38 L W R := by
  have := Nat.two_pow_pos H
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, r1, r2⟩ := lay
  unfold Owned38 LdWr38 WrD38
  omega

public theorem StepLay38.owned_ld (lay : StepLay38 w L V G W S H R) {a : ℕ} (h : Owned38 L a) :
    ¬ LdWr38 V W R a := by
  have := Nat.two_pow_pos H
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, r1, r2⟩ := lay
  unfold Owned38 at h
  unfold LdWr38
  omega

public theorem StepLay38.colRep (lay : StepLay38 w L V G W S H R) {m m' : Mem w} {v : ℕ → Bool}
    (h : ColRep38 m V G H R v) (O : Only (MachWr38 L W R) m m') : ColRep38 m' V G H R v := by
  have := Nat.two_pow_pos H
  have sv := supp38_le H v
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, r1, r2⟩ := lay
  obtain ⟨hv, hg, hl⟩ := h
  refine ⟨fun i hi ↦ (O _ (by omega) ?_).trans (hv i hi),
    fun j hj ↦ (O _ (by omega) ?_).trans (hg j hj), (O _ (by omega) ?_).trans hl⟩ <;>
    unfold MachWr38 Wr38 <;> omega

end GLayout

@[expose] public def stepFin38 (L : DictLayout38) (W S V G H R : ℕ) : Stmt :=
  .seq (internCol38 L W S V G H)
  (.seq (copyWordCell R (W + 6))
  (.seq (copyWordCell (W + 2) (W + 7))
  (.seq (storeConstCell H (W + 4))
  (.seq (storeConstCell 0 (W + 5)) (orRec38 L W S)))))

@[expose] public def stepG38 (L : DictLayout38) (W S V G H R : ℕ) (ldV ldW : Stmt) : Stmt :=
  .seq ldV (.seq (internCol38 L W S V G H) (.seq (copyWordCell (W + 2) R)
    (.seq ldW (stepFin38 L W S V G H R))))

@[expose] public def runG38 (L : DictLayout38) (W S V G H R : ℕ) :
    Stmt × Stmt → List (Stmt × Stmt) → Stmt
  | p, [] => stepG38 L W S V G H R p.1 p.2
  | p, q :: qs => .seq (stepG38 L W S V G H R p.1 p.2) (runG38 L W S V G H R q qs)

public theorem stepFin38_realFree (L : DictLayout38) (W S V G H R : ℕ) :
    (stepFin38 L W S V G H R).RealFree = true := rfl

public theorem stepG38_realFree (L : DictLayout38) (W S V G H R : ℕ) {ldV ldW : Stmt}
    (hV : ldV.RealFree = true) (hW : ldW.RealFree = true) :
    (stepG38 L W S V G H R ldV ldW).RealFree = true := by
  show (ldV.RealFree && ((internCol38 L W S V G H).RealFree &&
    ((copyWordCell (W + 2) R).RealFree &&
    (ldW.RealFree && (stepFin38 L W S V G H R).RealFree)))) = true
  rw [hV, hW, internCol38_realFree, stepFin38_realFree]
  rfl

public theorem runG38_realFree (L : DictLayout38) (W S V G H R : ℕ) :
    ∀ (p : Stmt × Stmt) (ps : List (Stmt × Stmt)),
      (∀ q ∈ p :: ps, q.1.RealFree = true ∧ q.2.RealFree = true) →
      (runG38 L W S V G H R p ps).RealFree = true
  | p, [], h => stepG38_realFree _ _ _ _ _ _ _ (h p List.mem_cons_self).1 (h p List.mem_cons_self).2
  | p, q :: qs, h => by
    show ((stepG38 L W S V G H R p.1 p.2).RealFree &&
      (runG38 L W S V G H R q qs).RealFree) = true
    rw [stepG38_realFree _ _ _ _ _ _ _ (h p List.mem_cons_self).1 (h p List.mem_cons_self).2,
      runG38_realFree L W S V G H R q qs fun r hr ↦ h r (List.mem_cons_of_mem _ hr)]
    rfl

section GStep
variable {w : ℕ} {L : DictLayout38} {V G W S H R : ℕ}

set_option maxHeartbeats 4000000 in

public theorem stepG38_spec (lay : StepLay38 w L V G W S H R) {Src : Mem w → Prop}
    {ldV ldW : Stmt} {u : ℕ → Bool} {c : Call} {cV cW : ℕ}
    (hV : LoadOK38 ldV Src V G W H R u c.v cV) (hW : LoadOK38 ldW Src V G W H R c.v c.w cW)
    (stab : ∀ m m', Src m → Only (StepWr38 L V R) m m' → Src m')
    {m : Mem w} (src : Src m) (col : ColRep38 m V G H R u) {P : List Call} {st : PState}
    {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (good : Good P st)
    (capD : cD + 12 * L.b * stepCnt38 H st c ≤ L.capD)
    (capC : cC + 24 * L.b * (step H st c).cnt ≤ L.capC)
    (capI : st.fresh + 3 * stepCnt38 H st c < L.capI) :
    MemSpec (stepG38 L W S V G H R ldV ldW) m fun k m' ↦ ∃ cD' cC',
      Holds m' (W + 2) (step H st c).out ∧ DictRep38 L m' (step H st c).st cD' cC' ∧
      cD' ≤ cD + 12 * L.b * stepCnt38 H st c ∧ cC' ≤ cC + 24 * L.b * (step H st c).cnt ∧
      ColRep38 m' V G H R c.w ∧ Only (StepWr38 L V R) m m' ∧
      k ≤ stepCost38 L.b H cV cW st c := by
  have lay' := lay
  have okk := lay.ok
  have := Nat.two_pow_pos H
  obtain ⟨fR1, nOR, nLR, nDR⟩ := lay.r_free
  have fR : R < 2 ^ w := by omega
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, vg, gw, ws, sk, hb, r1, r2⟩ := lay
  have hHw : H < 2 ^ w := by
    have := Nat.lt_two_pow_self (n := w); omega
  obtain ⟨wfA, goodB, repA', repB'⟩ := step_mid (H := H) c good
  have fA := internCol_fresh_le H c.v st
  have fB := internCol_fresh_le H c.w (internCol H c.v st).st
  have e : step H st c = orRec H 0 (internCol H c.v st).out
      (internCol H c.w (internCol H c.v st).st).out
      (internCol H c.w (internCol H c.v st).st).st := rfl
  unfold stepCnt38 at capD capI
  unfold stepCnt38 stepCost38
  rw [e] at capD capI capC ⊢
  have d1 : 12 * L.b * ((internCol H c.v st).cnt + (internCol H c.w (internCol H c.v st).st).cnt +
      (orRec H 0 (internCol H c.v st).out (internCol H c.w (internCol H c.v st).st).out
        (internCol H c.w (internCol H c.v st).st).st).cnt) =
      12 * L.b * (internCol H c.v st).cnt + 12 * L.b * (internCol H c.w (internCol H c.v st).st).cnt +
      12 * L.b * (orRec H 0 (internCol H c.v st).out (internCol H c.w (internCol H c.v st).st).out
        (internCol H c.w (internCol H c.v st).st).st).cnt := by ring
  rw [d1] at capD ⊢
  have sA := supp38_le H c.v
  have sB := supp38_le H c.w
  unfold stepG38 stepFin38

  refine MemSpec.bind (hV m src col) ?_
  rintro k1 m1 ⟨col1, l1, O1, hk1⟩
  have vC1 := col1.1
  have gC1 := col1.2.1
  have rep1 : DictRep38 L m1 st cD cC := rep.congr okk fun a fa ha ↦
    O1 a fa (lay'.owned_ld ha)

  refine MemSpec.bind (internCol38_spec (lay'.dLay sA) rep1 good.wf rfl vC1 gC1 (by omega)
    (by omega) l1) ?_
  rintro k2 m2 ⟨cDA, outA, repA, -, hDA, O2, hk2⟩
  refine MemSpec.bind (copyWordCell_spec (v := BitVec.ofNat w (internCol H c.v st).out) outA) ?_
  rintro k3 m3 ⟨rfl, rfl⟩
  have rep3 : DictRep38 L (cellUpdate m2 R (.word (BitVec.ofNat w (internCol H c.v st).out)))
      (internCol H c.v st).st cDA cC := repA.congr okk fun a fa ha ↦ by
    have : a ≠ R := fun h ↦ nOR (h ▸ ha)
    simp (disch := omega) only [cellUpdate_other]
  have R3 : Holds (cellUpdate m2 R (.word (BitVec.ofNat w (internCol H c.v st).out))) R
      (internCol H c.v st).out := by hread
  have OM3 : Only (MachWr38 L W R) m1
      (cellUpdate m2 R (.word (BitVec.ofNat w (internCol H c.v st).out))) :=
    Only.upd (O2.mono fun _ h ↦ lay'.wrD_mach h) (Or.inr rfl) fR
  have O3 : Only (StepWr38 L V R) m
      (cellUpdate m2 R (.word (BitVec.ofNat w (internCol H c.v st).out))) :=
    (O1.mono fun _ h ↦ lay'.ldWr h).trans (OM3.mono fun _ h ↦ lay'.machWr h)

  refine MemSpec.bind (hW _ (stab _ _ src O3) (lay'.colRep col1 OM3)) ?_
  rintro k4 m4 ⟨col4, l4, O4, hk4⟩
  have vC4 := col4.1
  have gC4 := col4.2.1
  have rep4 := rep3.congr okk fun a fa ha ↦ O4 a fa (lay'.owned_ld ha)
  have R4 : Holds m4 R (internCol H c.v st).out := (O4 R fR nLR).trans R3

  refine MemSpec.bind (internCol38_spec (lay'.dLay sB) rep4 wfA rfl vC4 gC4 (by omega)
    (by omega) l4) ?_
  rintro k5 m5 ⟨cDB, outB, repB, -, hDB, O5, hk5⟩
  have R5 : Holds m5 R (internCol H c.v st).out := (O5 R fR nDR).trans R4

  refine MemSpec.bind (copyWordCell_spec (v := BitVec.ofNat w (internCol H c.v st).out) R5) ?_
  rintro k6 m6 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec
    (v := BitVec.ofNat w (internCol H c.w (internCol H c.v st).st).out) (by hread)) ?_
  rintro k7 m7 ⟨rfl, rfl⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec

  refine MemSpec.mono (orRec38_spec lay'.orLay (repB.congr okk fun a fa ha ↦ by
      unfold Owned38 at ha
      simp (disch := omega) only [cellUpdate_other]) goodB ⟨le_rfl, by simp⟩ repA' repB'
    (by omega) (by omega) (by omega) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro k8 m8 ⟨cDO, cCO, out, repO, -, hDO, -, hCO, O8, hk8⟩
  have OM8 : Only (MachWr38 L W R) m4 m8 :=
    ((O5.mono fun _ h ↦ lay'.wrD_mach h).trans
      (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _)
        (Or.inl (Or.inl ⟨by omega, by omega⟩)) (by omega))
        (Or.inl (Or.inl ⟨by omega, by omega⟩)) (by omega))
        (Or.inl (Or.inl ⟨by omega, by omega⟩)) (by omega))
        (Or.inl (Or.inl ⟨by omega, by omega⟩)) (by omega))).trans (O8.mono fun _ h ↦ Or.inl h)
  refine ⟨cDO, cCO, out, repO, by omega, hCO, lay'.colRep col4 OM8, ?_, ?_⟩
  · exact (O3.trans (O4.mono fun _ h ↦ lay'.ldWr h)).trans (OM8.mono fun _ h ↦ lay'.machWr h)
  · nlinarith

end GStep

public theorem stepG38_safe {w : ℕ} {L : DictLayout38} {V G W S H R : ℕ} (U : Catalogue w)
    (lay : StepLay38 w L V G W S H R) {Src : Mem w → Prop}
    {ldV ldW : Stmt} (fV : ldV.RealFree = true) (fW : ldW.RealFree = true) {u : ℕ → Bool}
    {c : Call} {cV cW : ℕ}
    (hV : LoadOK38 ldV Src V G W H R u c.v cV) (hW : LoadOK38 ldW Src V G W H R c.v c.w cW)
    (stab : ∀ m m', Src m → Only (StepWr38 L V R) m m' → Src m')
    {m : Mem w} (src : Src m) (col : ColRep38 m V G H R u) {P : List Call} {st : PState}
    {cD cC : ℕ}
    (rep : DictRep38 L m st cD cC) (good : Good P st)
    (capD : cD + 12 * L.b * stepCnt38 H st c ≤ L.capD)
    (capC : cC + 24 * L.b * (step H st c).cnt ≤ L.capC)
    (capI : st.fresh + 3 * stepCnt38 H st c < L.capI) :
    SafeAtG U (stepG38 L W S V G H R ldV ldW) m :=
  SafeAtG.of_realFree_memSpec (stepG38_realFree L W S V G H R fV fW)
    (stepG38_spec lay hV hW stab src col rep good capD capC capI)

@[expose] public def nsDictS38 (n t g b : ℕ) : DictLayout38 :=
  { b := b, X := nsBase38 n t g + 2 * zz38 n + 9 * b + 24,
    Cd := nsBase38 n t g + 2 * zz38 n + 9 * b + 32, Cc := nsBase38 n t g + 2 * zz38 n + 9 * b + 49,
    Bd := nsBase38 n t g + zz38 n ^ 3, capD := trieCap38 n, Bc := regBase38 n t g 1,
    capC := trieCap38 n, inv := invBase38 n t g, capI := 4 * zz38 n ^ 6 }

@[expose] public def nsV38 (n t g : ℕ) : ℕ := nsBase38 n t g

@[expose] public def nsG38 (n t g : ℕ) : ℕ := nsBase38 n t g + zz38 n

@[expose] public def nsW38 (n t g : ℕ) : ℕ := nsBase38 n t g + 2 * zz38 n

@[expose] public def nsS38 (n t g : ℕ) : ℕ := nsBase38 n t g + 2 * zz38 n + 15

@[expose] public def nsR38 (n t g b : ℕ) : ℕ := nsBase38 n t g + 2 * zz38 n + 9 * b + 66

@[expose] public def nsStep38 (n t g b H : ℕ) (ldV ldW : Stmt) : Stmt :=
  stepG38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (nsV38 n t g) (nsG38 n t g) H
    (nsR38 n t g b) ldV ldW

@[expose] public def nsRun38 (n t g b H : ℕ) : Stmt × Stmt → List (Stmt × Stmt) → Stmt :=
  runG38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) (nsV38 n t g) (nsG38 n t g) H
    (nsR38 n t g b)

section NsLayout
variable {n t g b : ℕ}

public theorem nsSHead38 (hn : 32 ≤ n) (hb : b < wordWidth 96 n) :
    2 * zz38 n + 9 * b + 68 ≤ zz38 n ^ 3 := by
  obtain ⟨z, hl, -, -, hw, -⟩ := zz38_facts hn
  obtain ⟨h3, -⟩ := nsPow38 z
  omega

public theorem nsDictS38_ok (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) :
    (nsDictS38 n t g b).OK (wordWidth 96 n) := by
  obtain ⟨hk, hw⟩ := hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, -, top⟩ := nsNum38 hn ht hg hw
  have h0 := nsSHead38 hn hw
  have ci := capI38_le hn hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ci⟩ <;> simp only [nsDictS38, e1, e2, e3] <;> omega

public theorem nsH38 (hb : NsBits38 n b) {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    2 ^ H ≤ zz38 n ∧ H ≤ b := by
  refine ⟨Nat.pow_le_pow_right (by norm_num) hH, ?_⟩
  have := hb.1
  unfold keyBits38 at this
  omega

public theorem nsStepLay38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    StepLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsV38 n t g) (nsG38 n t g) (nsW38 n t g)
      (nsS38 n t g) H (nsR38 n t g b) := by
  obtain ⟨p, hHb⟩ := nsH38 hb hH
  have h0 := nsSHead38 hn hb.2
  refine ⟨nsDictS38_ok hn ht hg hb, ?_, ?_, ?_, ?_, hHb, ?_, ?_⟩ <;>
    simp only [nsDictS38, nsV38, nsG38, nsW38, nsS38, nsR38] <;> omega

public theorem nsSOrLay38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) :
    OrLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) H :=
  (nsStepLay38 hn ht hg hb hH).orLay

public theorem nsSDLay38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H len : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) (hl : len ≤ 2 ^ H) :
    DLay38 (wordWidth 96 n) (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g) H (nsV38 n t g)
      (nsG38 n t g) len :=
  (nsStepLay38 hn ht hg hb hH).dLay hl

public theorem nsStepWr38_inNs (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} (h : StepWr38 (nsDictS38 n t g b) (nsV38 n t g) (nsR38 n t g b) a) :
    InNs38 n t g a := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, -⟩ := nsNum38 hn ht hg hb
  have h0 := nsSHead38 hn hb
  simp only [StepWr38, Wr38, nsDictS38, nsV38, nsR38, e1, e2, e3] at h
  unfold InNs38
  rw [es]
  rcases h with (h | h | h | h) | h | h <;> omega

public theorem nsSOwned38_inNs (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ} (h : OwnedNs38 (nsDictS38 n t g b) a) : InNs38 n t g a := by
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, -⟩ := nsNum38 hn ht hg hb
  have h0 := nsSHead38 hn hb
  simp only [OwnedNs38, nsDictS38, e1, e2, e3] at h
  unfold InNs38
  rw [es]
  rcases h with h | h | h | h <;> omega

public theorem nsSDictRep38_other (hn : 32 ≤ n) {t' g' b' : ℕ} (hg : g < zz38 n)
    (ht' : t' < 36) (hg' : g' < zz38 n) (hb' : NsBits38 n b')
    (ne : (t, g) ≠ (t', g')) {m m' : Mem (wordWidth 96 n)} {st : PState} {cD cC : ℕ}
    (f : Only (InNs38 n t g) m m') (rep : DictRep38 (nsDictS38 n t' g' b') m st cD cC) :
    DictRep38 (nsDictS38 n t' g' b') m' st cD cC :=
  dictRep38_congrNs (nsDictS38_ok hn ht' hg' hb') rep fun a fa ho ↦ f a fa fun hw ↦ by
    obtain ⟨e1, e2⟩ := inNs38_unique hg hg' hw (nsSOwned38_inNs hn ht' hg' hb'.2 ho)
    exact ne (Prod.ext e1 e2)

public theorem nsStepWr38_arena (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {a : ℕ}
    (h : StepWr38 (nsDictS38 n t g b) (nsV38 n t g) (nsR38 n t g b) a) :
    ¬ InHeader38 n a ∧ ¬ InWs38 n a ∧ ¬ loop31Writes n a ∧ ¬ round31Writes n a ∧
      ¬ mn31W n a := by
  obtain ⟨-, -, -, h1, h2, h3, h4, -, -, -, h5⟩ := inNs38_arena hn ht hg (nsStepWr38_inNs hn ht hg hb h)
  exact ⟨h1, h2, h3, h4, h5⟩

end NsLayout

section NsStep
variable {n t g b : ℕ}

set_option maxHeartbeats 1000000 in

public theorem nsStep38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {Src : Mem (wordWidth 96 n) → Prop} {ldV ldW : Stmt}
    {u : ℕ → Bool} {c : Call} {cV cW : ℕ}
    (hV : LoadOK38 ldV Src (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) H (nsR38 n t g b) u c.v cV)
    (hW : LoadOK38 ldW Src (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) H (nsR38 n t g b) c.v c.w
      cW)
    (stab : ∀ m m', Src m → Only (InNs38 n t g) m m' → Src m')
    {m : Mem (wordWidth 96 n)} (src : Src m)
    (col : ColRep38 m (nsV38 n t g) (nsG38 n t g) H (nsR38 n t g b) u) {P : List Call}
    (hc : c ∈ P) {st : PState}
    {cD cC Q : ℕ} (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (good : Good P st)
    (bud : NsBudget38 b Q cD cC st) (hQ : Q + 3 * stepCnt38 H st c ≤ 3 * zz38 n ^ 6) :
    MemSpec (nsStep38 n t g b H ldV ldW) m fun k m' ↦ ∃ cD' cC',
      Holds m' (nsW38 n t g + 2) (step H st c).out ∧
      DictRep38 (nsDictS38 n t g b) m' (step H st c).st cD' cC' ∧ Good P (step H st c).st ∧
      NsBudget38 b (Q + 3 * stepCnt38 H st c) cD' cC' (step H st c).st ∧
      ColRep38 m' (nsV38 n t g) (nsG38 n t g) H (nsR38 n t g b) c.w ∧
      Only (InNs38 n t g) m m' ∧ k ≤ stepCost38 b H cV cW st c := by
  have lay := nsStepLay38 hn ht hg hb hH
  obtain ⟨cap1, cap2, cap3⟩ := nsCap38 (t := t) (g := g) hn hb.2 bud hQ
  have hO : (step H st c).cnt ≤ stepCnt38 H st c := by unfold stepCnt38; omega
  have cap2' : cC + 24 * b * (step H st c).cnt ≤ (nsDictS38 n t g b).capC :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hO) _) cap2
  refine MemSpec.mono (stepG38_spec lay hV hW
    (fun m m' h o ↦ stab m m' h (o.mono fun _ h ↦ nsStepWr38_inNs hn ht hg hb.2 h)) src col rep
    good cap1 cap2' cap3) ?_
  rintro k m' ⟨cD', cC', out, rep', h1, h2, col', O, hk⟩
  have eb : (nsDictS38 n t g b).b = b := rfl
  rw [eb] at h1 h2 hk
  have fr := step_fresh_le H st c
  have m24 := Nat.mul_le_mul_left (24 * b) hO
  obtain ⟨d1, d2, d3⟩ := bud
  refine ⟨cD', cC', out, rep', (step_spec hc H st good).1, ⟨?_, ?_, ?_⟩, col',
    O.mono fun _ h ↦ nsStepWr38_inNs hn ht hg hb.2 h, hk⟩
  · nlinarith
  · nlinarith
  · omega

set_option maxHeartbeats 1000000 in

public theorem nsStep38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {Src : Mem (wordWidth 96 n) → Prop} {ldV ldW : Stmt}
    (fV : ldV.RealFree = true) (fW : ldW.RealFree = true) {u : ℕ → Bool} {c : Call} {cV cW : ℕ}
    (hV : LoadOK38 ldV Src (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) H (nsR38 n t g b) u c.v cV)
    (hW : LoadOK38 ldW Src (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) H (nsR38 n t g b) c.v c.w
      cW)
    (stab : ∀ m m', Src m → Only (InNs38 n t g) m m' → Src m')
    {m : Mem (wordWidth 96 n)} (src : Src m)
    (col : ColRep38 m (nsV38 n t g) (nsG38 n t g) H (nsR38 n t g b) u) {P : List Call}
    (hc : c ∈ P) {st : PState}
    {cD cC Q : ℕ} (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (good : Good P st)
    (bud : NsBudget38 b Q cD cC st) (hQ : Q + 3 * stepCnt38 H st c ≤ 3 * zz38 n ^ 6) :
    SafeAtG U (nsStep38 n t g b H ldV ldW) m :=
  SafeAtG.of_realFree_memSpec (stepG38_realFree _ _ _ _ _ _ _ fV fW)
    (nsStep38_spec hn ht hg hb hH hV hW stab src col hc rep good bud hQ)

end NsStep

public theorem run_getLastD (H : ℕ) (c c' : Call) (cs : List Call) (st : PState) :
    (run H (c :: c' :: cs) st).1.getLastD 0 = (run H (c' :: cs) (step H st c).st).1.getLastD 0 := by
  simp only [run, List.getLastD_cons]

section NsRun
variable {n t g b : ℕ}

set_option maxHeartbeats 1000000 in

public theorem nsRun38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {Src : Mem (wordWidth 96 n) → Prop}
    (stab : ∀ m m', Src m → Only (InNs38 n t g) m m' → Src m') {cL : ℕ} {P : List Call} :
    ∀ (cs : List Call) (lds : List (Stmt × Stmt)) (c : Call) (ld : Stmt × Stmt) (u : ℕ → Bool)
      (st : PState) (m : Mem (wordWidth 96 n)) (cD cC Q : ℕ),
      LoadsOK38 Src (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) H (nsR38 n t g b) cL u (c :: cs)
        (ld :: lds) →
      (∀ c' ∈ c :: cs, c' ∈ P) → Src m →
      ColRep38 m (nsV38 n t g) (nsG38 n t g) H (nsR38 n t g b) u →
      DictRep38 (nsDictS38 n t g b) m st cD cC →
      Good P st → NsBudget38 b Q cD cC st → Q + 3 * runCnt38 H (c :: cs) st ≤ 3 * zz38 n ^ 6 →
      MemSpec (nsRun38 n t g b H ld lds) m fun k m' ↦ ∃ cD' cC',
        Holds m' (nsW38 n t g + 2) ((run H (c :: cs) st).1.getLastD 0) ∧
        DictRep38 (nsDictS38 n t g b) m' (run H (c :: cs) st).2.1 cD' cC' ∧
        Good P (run H (c :: cs) st).2.1 ∧
        NsBudget38 b (Q + 3 * runCnt38 H (c :: cs) st) cD' cC' (run H (c :: cs) st).2.1 ∧
        ColRep38 m' (nsV38 n t g) (nsG38 n t g) H (nsR38 n t g b) (cs.getLastD c).w ∧
        Only (InNs38 n t g) m m' ∧ k ≤ runCost38 b H cL (c :: cs) st
  | [], lds, c, ld, u, st, m, cD, cC, Q, hld, hP, src, col, rep, good, bud, hQ => by
    obtain ⟨l1, l2, lr⟩ := hld
    cases lds with
    | cons x xs => simp [LoadsOK38] at lr
    | nil =>
    have hq : Q + 3 * stepCnt38 H st c ≤ 3 * zz38 n ^ 6 := by simpa [runCnt38] using hQ
    refine MemSpec.mono (nsStep38_spec hn ht hg hb hH l1 l2 stab src col (hP c List.mem_cons_self)
      rep good bud hq) ?_
    rintro k m' ⟨cD', cC', out, rep', good', bud', col', O, hk⟩
    have e1 : runCnt38 H [c] st = stepCnt38 H st c := by simp [runCnt38]
    refine ⟨cD', cC', out, rep', good', by rw [e1]; exact bud', col', O, ?_⟩
    simp only [runCost38]
    omega
  | c' :: cs, lds, c, ld, u, st, m, cD, cC, Q, hld, hP, src, col, rep, good, bud, hQ => by
    obtain ⟨l1, l2, lr⟩ := hld
    cases lds with
    | nil => simp [LoadsOK38] at lr
    | cons ld' lds' =>
    have ecnt : runCnt38 H (c :: c' :: cs) st =
        stepCnt38 H st c + runCnt38 H (c' :: cs) (step H st c).st := rfl
    have hq : Q + 3 * stepCnt38 H st c ≤ 3 * zz38 n ^ 6 := by rw [ecnt] at hQ; omega
    show MemSpec (.seq (nsStep38 n t g b H ld.1 ld.2) (nsRun38 n t g b H ld' lds')) m _
    refine MemSpec.bind (nsStep38_spec hn ht hg hb hH l1 l2 stab src col (hP c List.mem_cons_self)
      rep good bud hq) ?_
    rintro k1 m1 ⟨cD1, cC1, -, rep1, good1, bud1, col1, O1, hk1⟩
    refine MemSpec.mono (nsRun38_spec hn ht hg hb hH stab cs lds' c' ld' c.w (step H st c).st m1
      cD1 cC1 (Q + 3 * stepCnt38 H st c) lr
      (fun x hx ↦ hP x (List.mem_cons_of_mem _ hx)) (stab _ _ src O1) col1 rep1 good1 bud1
      (by rw [ecnt] at hQ; omega)) ?_
    rintro k2 m2 ⟨cD2, cC2, out2, rep2, good2, bud2, col2, O2, hk2⟩
    have e3 : Q + 3 * runCnt38 H (c :: c' :: cs) st =
        Q + 3 * stepCnt38 H st c + 3 * runCnt38 H (c' :: cs) (step H st c).st := by
      rw [ecnt]; ring
    refine ⟨cD2, cC2, by rw [run_getLastD]; exact out2, rep2, good2, by rw [e3]; exact bud2,
      by rw [List.getLastD_cons]; exact col2, O1.trans O2, ?_⟩
    show k1 + k2 ≤ stepCost38 b H cL cL st c + runCost38 b H cL (c' :: cs) (step H st c).st
    exact Nat.add_le_add hk1 hk2

end NsRun

public theorem runCnt38_le {P : List Call} (H : ℕ) : ∀ (cs : List Call) (st : PState),
    (∀ c ∈ cs, c ∈ P) → Good P st →
    runCnt38 H cs st ≤ 2 * cs.length + 2 * H * suppSum38 H cs + (run H cs st).2.2
  | [], st, _, _ => by simp [runCnt38]
  | c :: cs, st, hP, good => by
    have ih := runCnt38_le H cs (step H st c).st (fun c' h ↦ hP c' (List.mem_cons_of_mem _ h))
      (step_spec (hP c List.mem_cons_self) H st good).1
    have hA := internCol_cnt_le H c.v st good.wf
    have hB := internCol_cnt_le H c.w (internCol H c.v st).st (step_mid (H := H) c good).1
    show stepCnt38 H st c + runCnt38 H cs (step H st c).st ≤ 2 * (cs.length + 1) +
      2 * H * (supp38 H c.v + supp38 H c.w + suppSum38 H cs) +
      ((step H st c).cnt + (run H cs (step H st c).st).2.2)
    unfold stepCnt38
    nlinarith

public theorem runCost38_le {P : List Call} (b H cL : ℕ) : ∀ (cs : List Call) (st : PState),
    (∀ c ∈ cs, c ∈ P) → Good P st →
    runCost38 b H cL cs st ≤ cs.length * (2 * cL + 2 * (1044 * b + 900) + 242) +
      H * (2088 * b + 1840) * suppSum38 H cs + (2100 * b + 960) * (run H cs st).2.2
  | [], st, _, _ => by simp [runCost38]
  | c :: cs, st, hP, good => by
    have ih := runCost38_le b H cL cs (step H st c).st
      (fun c' h ↦ hP c' (List.mem_cons_of_mem _ h)) (step_spec (hP c List.mem_cons_self) H st good).1
    have hA := Nat.mul_le_mul_left (1044 * b + 900) (internCol_cnt_le H c.v st good.wf)
    have hB := Nat.mul_le_mul_left (1044 * b + 900)
      (internCol_cnt_le H c.w (internCol H c.v st).st (step_mid (H := H) c good).1)
    show stepCost38 b H cL cL st c + runCost38 b H cL cs (step H st c).st ≤
      (cs.length + 1) * (2 * cL + 2 * (1044 * b + 900) + 242) +
      H * (2088 * b + 1840) * (supp38 H c.v + supp38 H c.w + suppSum38 H cs) +
      (2100 * b + 960) * ((step H st c).cnt + (run H cs (step H st c).st).2.2)
    unfold stepCost38
    nlinarith

public theorem run38_F11 {P : List Call} (H : ℕ) (cs : List Call) (st : PState)
    (hP : ∀ c ∈ cs, c ∈ P) (good : Good P st) :
    (run H cs st).2.2 + 2 * st.cache.length ≤ cs.length + 2 * (run H cs st).2.1.cache.length :=
  (run_spec H cs st hP good).2.2.2

@[expose] public def sv1 : ℕ → Bool := fun i ↦ i == 0
@[expose] public def sv2 : ℕ → Bool := fun i ↦ i == 1

@[expose] public def demoCalls38 : List Call := [⟨sv1, sv2⟩, ⟨sv2, sv1⟩]

@[expose] public def demoFin38 : PState :=
  ⟨[⟨1, 0, 1, 1, 3⟩, ⟨1, 0, 0, 1, 2⟩, ⟨1, 0, 1, 0, 1⟩],
   [⟨1, 0, 2, 1, 3⟩, ⟨0, 1, 1, 0, 1⟩, ⟨0, 0, 0, 1, 1⟩, ⟨1, 0, 1, 2, 3⟩, ⟨0, 1, 0, 1, 1⟩,
    ⟨0, 0, 1, 0, 1⟩], 4⟩

public theorem demo_run38 :
    (internCol 1 sv1 PState.empty).out = 1 ∧
    (internCol 1 sv2 (internCol 1 sv1 PState.empty).st).out = 2 ∧
    run 1 [⟨sv1, sv2⟩, ⟨sv2, sv1⟩] PState.empty = ([3, 3], demoFin38, 6) ∧
    runCnt38 1 [⟨sv1, sv2⟩, ⟨sv2, sv1⟩] PState.empty = 18 ∧
    dec demoFin38.dict 1 0 3 = [true, true] ∧
    supp38 1 sv1 = 1 ∧ supp38 1 sv2 = 1 ∧
    gAt (chgRows 1 (fun _ ↦ false) sv1) 0 = 0 ∧ gAt (chgRows 1 (fun _ ↦ false) sv2) 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

@[expose] public def ldDemo38 (n t g b x0 x1 gv : ℕ) : Stmt :=
  .seq (storeConstCell x0 (nsV38 n t g))
  (.seq (storeConstCell x1 (nsV38 n t g + 1))
  (.seq (storeConstCell gv (nsG38 n t g))
  (.seq (storeConstCell 1 (nsW38 n t g + 8)) (storeConstCell 1 (nsR38 n t g b + 1)))))

set_option maxHeartbeats 1000000 in
public theorem ldDemo38_ok {n t g b : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : b < wordWidth 96 n) {u v : ℕ → Bool} {x0 x1 gv : ℕ}
    (h0 : (if v 0 then 1 else 0) = x0) (h1 : (if v 1 then 1 else 0) = x1) (hs : supp38 1 v = 1)
    (hg0 : gAt (chgRows 1 (fun _ ↦ false) v) 0 = gv) (b0 : x0 ≤ 1) (b1 : x1 ≤ 1) (b2 : gv ≤ 1) :
    LoadOK38 (ldDemo38 n t g b x0 x1 gv) (fun _ : Mem (wordWidth 96 n) ↦ True) (nsV38 n t g)
      (nsG38 n t g) (nsW38 n t g) 1 (nsR38 n t g b) u v 15 := by
  intro m _ _
  obtain ⟨-, -, -, -, a5, -, -, -, -, top⟩ := nsNum38 hn ht hg hb
  have h00 := nsSHead38 hn hb
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, -, p7, -⟩ := nsPow38 z
  unfold ldDemo38 ColRep38 nsV38 nsG38 nsW38 nsR38
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mlast storeConstCell_spec
  refine ⟨⟨fun i hi ↦ ?_, fun j hj ↦ ?_, ?_⟩, ?_, ?_, by omega⟩
  · have hi' : i < 2 := by simpa using hi
    interval_cases i
    · rw [h0]; hread
    · rw [h1]; hread
  · rw [hs] at hj
    interval_cases j
    rw [hg0]; hread
  · rw [hs]; hread
  · rw [hs]; hread
  · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) ?_ ?_) ?_ ?_) ?_ ?_)
      ?_ ?_) ?_ ?_ <;> first | (unfold LdWr38; omega) | omega

@[expose] public def ldA38 (n t g b : ℕ) : Stmt := ldDemo38 n t g b 1 0 0
@[expose] public def ldB38 (n t g b : ℕ) : Stmt := ldDemo38 n t g b 0 1 1

public theorem ldA38_realFree (n t g b : ℕ) : (ldA38 n t g b).RealFree = true := rfl
public theorem ldB38_realFree (n t g b : ℕ) : (ldB38 n t g b).RealFree = true := rfl

@[expose] public def demo38 (n t g : ℕ) : Stmt :=
  .seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeConstCell 0 (nsV38 n t g))
  (.seq (storeConstCell 0 (nsV38 n t g + 1))
  (.seq (storeConstCell 0 (nsR38 n t g (keyBits38 n) + 1))
    (nsRun38 n t g (keyBits38 n) 1 (ldA38 n t g (keyBits38 n), ldB38 n t g (keyBits38 n))
      [(ldB38 n t g (keyBits38 n), ldA38 n t g (keyBits38 n))]))))

public theorem demo38_realFree (n t g : ℕ) : (demo38 n t g).RealFree = true := rfl

set_option maxHeartbeats 4000000 in

public theorem demo38_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (demo38 n t g) m fun k m' ↦ Holds m' (nsW38 n t g + 2) 3 ∧ ∃ cD cC,
      DictRep38 (nsDictS38 n t g (keyBits38 n)) m' demoFin38 cD cC ∧
      NsBudget38 (keyBits38 n) 54 cD cC demoFin38 ∧
      k ≤ 42 + runCost38 (keyBits38 n) 1 15 [⟨sv1, sv2⟩, ⟨sv2, sv1⟩] PState.empty := by
  have hb := (nsHyp38_sat hn).1
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨-, -, -, -, a5, e1, -, -, -, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, p11, p7, -, p6⟩ := nsPow38 z
  have l6 := ell38 hn
  obtain ⟨-, -, hrun, hcnt, -, s1, s2, g1, g2⟩ := demo_run38
  have okA : ∀ u, LoadOK38 (ldA38 n t g (keyBits38 n)) (fun _ : Mem (wordWidth 96 n) ↦ True)
      (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) 1 (nsR38 n t g (keyBits38 n)) u sv1 15 :=
    fun _ ↦ ldDemo38_ok hn ht hg hb.2 (by decide) (by decide) s1 g1 (by omega) (by omega)
      (by omega)
  have okB : ∀ u, LoadOK38 (ldB38 n t g (keyBits38 n)) (fun _ : Mem (wordWidth 96 n) ↦ True)
      (nsV38 n t g) (nsG38 n t g) (nsW38 n t g) 1 (nsR38 n t g (keyBits38 n)) u sv2 15 :=
    fun _ ↦ ldDemo38_ok hn ht hg hb.2 (by decide) (by decide) s2 g2 (by omega) (by omega)
      (by omega)
  unfold demo38
  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro c0 m0 ⟨R0, -, -, rfl⟩
  have fV : nsV38 n t g + 1 < nsR38 n t g (keyBits38 n) + 1 := by
    simp only [nsV38, nsR38]; omega
  have fR : nsR38 n t g (keyBits38 n) + 1 < 2 ^ wordWidth 96 n := by
    simp only [nsR38]; omega
  have fR' : nsR38 n t g (keyBits38 n) + 1 < (nsDictS38 n t g (keyBits38 n)).Bd := by
    simp only [nsR38, nsDictS38]; omega
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  have col0 : ColRep38 (cellUpdate (cellUpdate (cellUpdate m0 (nsV38 n t g)
      (.word (BitVec.ofNat (wordWidth 96 n) 0))) (nsV38 n t g + 1)
      (.word (BitVec.ofNat (wordWidth 96 n) 0))) (nsR38 n t g (keyBits38 n) + 1)
      (.word (BitVec.ofNat (wordWidth 96 n) 0)))
      (nsV38 n t g) (nsG38 n t g) 1 (nsR38 n t g (keyBits38 n)) (fun _ ↦ false) := by
    have s0 : supp38 1 (fun _ ↦ false) = 0 := rfl
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ absurd hj (by rw [s0]; omega), ?_⟩
    · have hi' : i < 2 := by simpa using hi
      interval_cases i
      · show Holds _ (nsV38 n t g + 0) 0; hread
      · show Holds _ (nsV38 n t g + 1) 0; hread
    · rw [s0]; hread
  refine MemSpec.mono (nsRun38_spec (P := [⟨sv1, sv2⟩, ⟨sv2, sv1⟩])
    (Src := fun _ : Mem (wordWidth 96 n) ↦ True)
    (cL := 15) (H := 1) hn ht hg hb (by omega) (fun _ _ _ _ ↦ trivial) [⟨sv2, sv1⟩]
    [(ldB38 n t g (keyBits38 n), ldA38 n t g (keyBits38 n))] ⟨sv1, sv2⟩
    (ldA38 n t g (keyBits38 n), ldB38 n t g (keyBits38 n)) (fun _ ↦ false) PState.empty _ 1 1 0
    ⟨okA _, okB _, okB _, okA _, trivial⟩ (fun _ h ↦ h) trivial col0
    (R0.congr ok fun i fi ho ↦ by
      simp only [Owned38, nsDictS38, nsV38, nsR38] at ho ⊢
      rcases ho with rfl | rfl | rfl | hb1 <;> simp (disch := omega) only [cellUpdate_other])
    (PState.empty_good _) (nsBudget38_init _) (by rw [hcnt]; omega)) ?_
  rintro k m' ⟨cD, cC, out, rep, -, bud, -, -, hk⟩
  rw [hrun] at out rep bud
  rw [hcnt] at bud
  exact ⟨out, cD, cC, rep, bud, by omega⟩

public theorem demo38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (demo38 n t g) m :=
  SafeAtG.of_realFree_memSpec (demo38_realFree n t g) (demo38_spec hn ht hg m)

end BeyondImp038StepMachine

#print axioms BeyondImp038StepMachine.supp38_le
#print axioms BeyondImp038StepMachine.internD_fresh_le
#print axioms BeyondImp038StepMachine.internCol_cnt_le
#print axioms BeyondImp038StepMachine.step_mid
#print axioms BeyondImp038StepMachine.step_fresh_le
#print axioms BeyondImp038StepMachine.StepLay38.orLay
#print axioms BeyondImp038StepMachine.StepLay38.dLay
#print axioms BeyondImp038StepMachine.StepLay38.r_free
#print axioms BeyondImp038StepMachine.StepLay38.colRep
#print axioms BeyondImp038StepMachine.stepG38_realFree
#print axioms BeyondImp038StepMachine.stepG38_spec
#print axioms BeyondImp038StepMachine.stepG38_safe
#print axioms BeyondImp038StepMachine.nsSHead38
#print axioms BeyondImp038StepMachine.nsDictS38_ok
#print axioms BeyondImp038StepMachine.nsStepLay38
#print axioms BeyondImp038StepMachine.nsSOrLay38
#print axioms BeyondImp038StepMachine.nsSDLay38
#print axioms BeyondImp038StepMachine.nsStepWr38_inNs
#print axioms BeyondImp038StepMachine.nsSOwned38_inNs
#print axioms BeyondImp038StepMachine.nsSDictRep38_other
#print axioms BeyondImp038StepMachine.nsStepWr38_arena
#print axioms BeyondImp038StepMachine.nsStep38_spec
#print axioms BeyondImp038StepMachine.nsStep38_safe
#print axioms BeyondImp038StepMachine.run_getLastD
#print axioms BeyondImp038StepMachine.nsRun38_spec
#print axioms BeyondImp038StepMachine.runCnt38_le
#print axioms BeyondImp038StepMachine.runCost38_le
#print axioms BeyondImp038StepMachine.run38_F11
#print axioms BeyondImp038StepMachine.demo_run38
#print axioms BeyondImp038StepMachine.ldDemo38_ok
#print axioms BeyondImp038StepMachine.demo38_spec
#print axioms BeyondImp038StepMachine.demo38_realFree
#print axioms BeyondImp038StepMachine.demo38_safe
#print axioms BeyondImp038StepMachine.runG38_realFree
#print axioms BeyondImp038StepMachine.StepLay38.machWr
#print axioms BeyondImp038StepMachine.StepLay38.wrD_mach
#print axioms BeyondImp038StepMachine.StepLay38.owned_ld
#print axioms BeyondImp038StepMachine.StepLay38.ldWr
