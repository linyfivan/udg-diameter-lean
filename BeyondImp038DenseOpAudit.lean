module

public import BeyondImp038PotentialBridgeAudit

set_option autoImplicit false

namespace BeyondImp038DenseOp

open BeyondImp038PersistentOr BeyondImp038PotentialBridge

@[expose] public def pre (ev : List (ℕ × ℕ)) (s : ℕ) : ℕ → Bool :=
  fun i => ev.countP (fun e => decide (e.1 < s ∧ e.2 = i)) % 2 == 1

@[expose] public def evRows (ev : List (ℕ × ℕ)) (p : ℕ) : List ℕ :=
  (ev.filter (fun e => decide (e.1 = p))).map Prod.snd

@[expose] public def zcol : ℕ → Bool := fun _ => false

@[expose] public def srcIds38 (H : ℕ) (ev : List (ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → PState → List (ℕ × ℕ) × PState × ℕ
  | _, [], _, st => ([], st, 0)
  | s, c :: cs, a, st =>
    let r := internD (pre ev (s + 1)) (evRows ev s) H 0 a st
    let t := srcIds38 H ev (s + 1) cs r.out r.st
    ((c, r.out) :: t.1, t.2.1, r.cnt + t.2.2)

@[expose] public def look38 (ids : List (ℕ × ℕ)) (c : ℕ) : ℕ := (ids.lookup c).getD 0

@[expose] public def orRun38 (H : ℕ) : List (ℕ × ℕ) → PState → List ℕ × PState × ℕ
  | [], st => ([], st, 0)
  | ab :: rs, st =>
    let r := orRec H 0 ab.1 ab.2 st
    let t := orRun38 H rs r.st
    (r.out :: t.1, t.2.1, r.cnt + t.2.2)

@[expose] public def outRows38 (d : List DEnt) (H : ℕ) : List ℕ → List (List ℕ) × ℕ
  | a :: b :: rest =>
    let r := desc d H 0 a b
    let t := outRows38 d H (b :: rest)
    (r.1 :: t.1, r.2 + t.2)
  | _ => ([], 0)

public structure DenseReq38 where
  H : ℕ
  N : ℕ
  ordA : List ℕ
  ordB : List ℕ
  ordU : List ℕ
  evA : List (ℕ × ℕ)
  evB : List (ℕ × ℕ)
  deriving DecidableEq, Repr

public structure DenseRes38 where
  idsA : List (ℕ × ℕ)
  idsB : List (ℕ × ℕ)
  reqs : List (ℕ × ℕ)
  outs : List ℕ
  rows : List (List ℕ)
  st : PState
  workA : ℕ
  workB : ℕ
  workOr : ℕ
  workDesc : ℕ

@[expose] public def denseOp38 (q : DenseReq38) (st : PState) : DenseRes38 :=
  let sA := srcIds38 q.H q.evA 0 q.ordA 0 st
  let sB := srcIds38 q.H q.evB 0 q.ordB 0 sA.2.1
  let reqs := q.ordU.map (fun c => (look38 sA.1 c, look38 sB.1 c))
  let o := orRun38 q.H reqs sB.2.1
  let d := outRows38 o.2.1.dict q.H (0 :: (o.1 ++ [0]))
  ⟨sA.1, sB.1, reqs, o.1, d.1, o.2.1, sA.2.2, sB.2.2, o.2.2, d.2⟩

public structure ReqOK38 (q : DenseReq38) (A B : ℕ → ℕ → Bool) : Prop where
  permA : q.ordA.Perm (List.range q.N)
  permB : q.ordB.Perm (List.range q.N)
  permU : q.ordU.Perm (List.range q.N)
  evA : ∀ j < q.ordA.length, ∀ i < 2 ^ q.H, A (q.ordA.getD j 0) i = pre q.evA (j + 1) i
  evB : ∀ j < q.ordB.length, ∀ i < 2 ^ q.H, B (q.ordB.getD j 0) i = pre q.evB (j + 1) i

@[expose] public def ucols38 (q : DenseReq38) (A B : ℕ → ℕ → Bool) : List (ℕ → Bool) :=
  q.ordU.map (fun c => orV (A c) (B c))

@[expose] public def calls38 (q : DenseReq38) (A B : ℕ → ℕ → Bool) : List Call :=
  q.ordU.map (fun c => ⟨A c, B c⟩)

@[expose] public def adjChg38 (H : ℕ) : List (ℕ → Bool) → List (List ℕ)
  | v :: w :: rest => chgRows H v w :: adjChg38 H (w :: rest)
  | _ => []

@[expose] public def runsFrom38 : Bool → List Bool → ℕ
  | _, [] => 0
  | p, b :: bs => (if b && !p then 1 else 0) + runsFrom38 b bs

@[expose] public def runs38 (bs : List Bool) : ℕ := runsFrom38 false bs

@[expose] public def LU38 (H : ℕ) (cols : List (ℕ → Bool)) : ℕ :=
  ((List.range' 0 (2 ^ H)).map (fun i => runs38 (cols.map (fun v => v i)))).sum

@[expose] public def trans38 : Bool → List Bool → ℕ
  | p, [] => if p then 1 else 0
  | p, b :: bs => (if p != b then 1 else 0) + trans38 b bs

theorem trans38_eq : ∀ (bs : List Bool) (p : Bool),
    trans38 p bs = 2 * runsFrom38 p bs + (if p then 1 else 0)
  | [], p => by simp [trans38, runsFrom38]
  | b :: bs, p => by
    rw [trans38, runsFrom38, trans38_eq bs b]
    cases p <;> cases b <;> simp <;> omega

theorem len_filter_sum (L : List ℕ) (f : ℕ → Bool) :
    (L.filter f).length = (L.map (fun i => if f i then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases h : f i
    · simp [h, ih]; omega
    · simp [h, ih]

theorem hamAll_sentinel (H : ℕ) : ∀ (cols : List (ℕ → Bool)) (p : ℕ → Bool),
    hamAll H (p :: (cols ++ [zcol])) =
      ((List.range' 0 (2 ^ H)).map (fun i => trans38 (p i) (cols.map (fun v => v i)))).sum
  | [], p => by
    simp only [List.nil_append, hamAll, chgRows, len_filter_sum, List.map_nil, trans38, zcol]
    rw [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    cases p i <;> rfl
  | c :: cs, p => by
    have e : hamAll H (p :: ((c :: cs) ++ [zcol])) =
        (chgRows H p c).length + hamAll H (c :: (cs ++ [zcol])) := rfl
    rw [e, hamAll_sentinel H cs c, chgRows, len_filter_sum, ← List.sum_map_add]
    rfl

public theorem hamAll_sentinel_eq_two_LU38 (H : ℕ) (cols : List (ℕ → Bool)) :
    hamAll H (zcol :: (cols ++ [zcol])) = 2 * LU38 H cols := by
  rw [hamAll_sentinel, LU38, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [trans38_eq]
  simp [zcol, runs38]

theorem countP_lt_succ (ev : List (ℕ × ℕ)) (s i : ℕ) :
    ev.countP (fun e => decide (e.1 < s + 1 ∧ e.2 = i)) =
      ev.countP (fun e => decide (e.1 < s ∧ e.2 = i)) +
        ev.countP (fun e => decide (e.1 = s ∧ e.2 = i)) := by
  induction ev with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

theorem pre_chg (ev : List (ℕ × ℕ)) (s i : ℕ) (h : pre ev (s + 1) i ≠ pre ev s i) :
    i ∈ evRows ev s := by
  have hpos : 0 < ev.countP (fun e => decide (e.1 = s ∧ e.2 = i)) := by
    rcases Nat.eq_zero_or_pos (ev.countP (fun e => decide (e.1 = s ∧ e.2 = i))) with h0 | h0
    · exact absurd (by simp only [pre]; rw [countP_lt_succ, h0, Nat.add_zero]) h
    · exact h0
  obtain ⟨e, he, hp⟩ := List.countP_pos_iff.1 hpos
  simp only [decide_eq_true_eq] at hp
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [hp.1]⟩, hp.2⟩

theorem pre_zero (ev : List (ℕ × ℕ)) : pre ev 0 = zcol := by
  funext i
  simp [pre, zcol]

theorem evRows_length (ev : List (ℕ × ℕ)) (s : ℕ) :
    (evRows ev s).length = ev.countP (fun e => decide (e.1 = s)) := by
  simp [evRows, List.countP_eq_length_filter]

theorem countP_window (ev : List (ℕ × ℕ)) (s n : ℕ) :
    ev.countP (fun e => decide (e.1 = s)) +
        ev.countP (fun e => decide (s + 1 ≤ e.1 ∧ e.1 < s + 1 + n)) =
      ev.countP (fun e => decide (s ≤ e.1 ∧ e.1 < s + (n + 1))) := by
  induction ev with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, decide_eq_true_eq] at ih ⊢
    split_ifs <;> omega

theorem good_of_dict' {P : List Call} {s t : PState} (g : Good P s) (wf : WF t.dict t.fresh)
    (hsub : s.dict ⊆ t.dict) (hc : t.cache = s.cache) : Good P t where
  wf := wf
  nd := hc ▸ g.nd
  disc := by
    rw [hc]
    intro c hcm
    obtain ⟨q, hq, h1, h2, h3⟩ := g.disc c hcm
    exact ⟨q, hq, rep_mono hsub h1, rep_mono hsub h2, rep_mono hsub h3⟩

theorem rep_zcol (d : List DEnt) (H : ℕ) : Rep d H 0 0 (blk zcol H 0) := by
  show Rep d H 0 0 (blk (fun _ => false) H 0)
  rw [blk_false]; exact rep_zero _ _ _

public theorem srcIds38_spec (H : ℕ) (ev : List (ℕ × ℕ)) (A : ℕ → ℕ → Bool) :
    ∀ (cs : List ℕ) (s a : ℕ) (st : PState), WF st.dict st.fresh →
      Rep st.dict H 0 a (blk (pre ev s) H 0) →
      (∀ j < cs.length, ∀ i < 2 ^ H, A (cs.getD j 0) i = pre ev (s + j + 1) i) →
      WF (srcIds38 H ev s cs a st).2.1.dict (srcIds38 H ev s cs a st).2.1.fresh ∧
      Ext st (srcIds38 H ev s cs a st).2.1 ∧ (srcIds38 H ev s cs a st).2.1.cache = st.cache ∧
      (srcIds38 H ev s cs a st).1.map Prod.fst = cs ∧
      (∀ x ∈ (srcIds38 H ev s cs a st).1,
        Rep (srcIds38 H ev s cs a st).2.1.dict H 0 x.2 (blk (A x.1) H 0)) ∧
      (srcIds38 H ev s cs a st).2.2 ≤
        cs.length + 2 * H * ev.countP (fun e => decide (s ≤ e.1 ∧ e.1 < s + cs.length)) := by
  intro cs
  induction cs with
  | nil => intro s a st wf _ _; simp [srcIds38, wf, Ext.refl]
  | cons c cs ih =>
    intro s a st wf ha hA
    have hchg : ∀ j < 2 ^ H, pre ev (s + 1) (0 * 2 ^ H + j) ≠ pre ev s (0 * 2 ^ H + j) →
        0 * 2 ^ H + j ∈ evRows ev s := fun j _ h => pre_chg ev s _ h
    obtain ⟨w1, x1, c1, r1, n1, -⟩ :=
      internD_spec (pre ev (s + 1)) (pre ev s) (evRows ev s) H 0 a st wf ha hchg
    set R := internD (pre ev (s + 1)) (evRows ev s) H 0 a st with hR
    have hA' : ∀ j < cs.length, ∀ i < 2 ^ H, A (cs.getD j 0) i = pre ev (s + 1 + j + 1) i := by
      intro j hj i hi
      have := hA (j + 1) (by simp; omega) i hi
      rw [show s + 1 + j + 1 = s + (j + 1) + 1 by omega]
      simpa using this
    obtain ⟨w2, x2, c2, m2, r2, n2⟩ := ih (s + 1) R.out R.st w1 r1 hA'
    set T := srcIds38 H ev (s + 1) cs R.out R.st with hT
    have e : srcIds38 H ev s (c :: cs) a st = ((c, R.out) :: T.1, T.2.1, R.cnt + T.2.2) := rfl
    have hblk : blk (A c) H 0 = blk (pre ev (s + 1)) H 0 := by
      rw [blk_eq_iff]
      intro j hj
      simpa using hA 0 (by simp) j (by simpa using hj)
    rw [e]
    refine ⟨w2, x1.trans x2, c2.trans c1, by simp [m2], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hblk]; exact rep_mono x2.dict.subset r1
      · exact r2 x hx
    · have hcp : (evRows ev s).countP (inBlk H 0) ≤ ev.countP (fun e => decide (e.1 = s)) :=
        (List.countP_le_length).trans (evRows_length ev s).le
      have hw := countP_window ev s cs.length
      simp only [List.length_cons]
      have m1 : 2 * H * (evRows ev s).countP (inBlk H 0) ≤
          2 * H * ev.countP (fun e => decide (e.1 = s)) := Nat.mul_le_mul_left _ hcp
      have : 2 * H * ev.countP (fun e => decide (s ≤ e.1 ∧ e.1 < s + (cs.length + 1))) =
          2 * H * ev.countP (fun e => decide (e.1 = s)) +
            2 * H * ev.countP (fun e => decide (s + 1 ≤ e.1 ∧ e.1 < s + 1 + cs.length)) := by
        rw [← hw]; ring
      omega

public theorem srcIds38_node_domain (H : ℕ) (ev : List (ℕ × ℕ)) :
    ∀ (cs : List ℕ) (s a : ℕ) (st : PState), StOK38 H st →
      StOK38 H (srcIds38 H ev s cs a st).2.1 := by
  intro cs
  induction cs with
  | nil => intro s a st hs; exact hs
  | cons c cs ih =>
    intro s a st hs
    exact ih _ _ _ (internD_node_domain38 _ _ H 0 a st (nodeOK_root38 H) hs)

public theorem orRun38_spec {P : List Call} (H : ℕ) :
    ∀ (rs : List (ℕ × ℕ)) (qs : List Call) (st : PState), Good P st →
      List.Forall₂ (fun ab q => q ∈ P ∧ Rep st.dict H 0 ab.1 (blk q.v H 0) ∧
        Rep st.dict H 0 ab.2 (blk q.w H 0)) rs qs →
      Good P (orRun38 H rs st).2.1 ∧ Ext st (orRun38 H rs st).2.1 ∧
      List.Forall₂ (fun u q => Rep (orRun38 H rs st).2.1.dict H 0 u (blk (orV q.v q.w) H 0))
        (orRun38 H rs st).1 qs ∧
      (orRun38 H rs st).2.2 + 2 * st.cache.length ≤
        rs.length + 2 * (orRun38 H rs st).2.1.cache.length := by
  intro rs
  induction rs with
  | nil =>
    intro qs st g hf
    cases hf
    exact ⟨g, Ext.refl _, List.Forall₂.nil, by simp [orRun38]⟩
  | cons ab rs ih =>
    intro qs st g hf
    rcases hf with _ | ⟨⟨hq, ha, hb⟩, hf⟩
    obtain ⟨g1, x1, r1, c1, -⟩ := orRec_spec hq H 0 ab.1 ab.2 st g ha hb
    set R := orRec H 0 ab.1 ab.2 st with hR
    have hf' := List.Forall₂.imp (S := fun (ab : ℕ × ℕ) (q : Call) => q ∈ P ∧
      Rep R.st.dict H 0 ab.1 (blk q.v H 0) ∧ Rep R.st.dict H 0 ab.2 (blk q.w H 0))
      (fun _ _ h => ⟨h.1, rep_mono x1.dict.subset h.2.1, rep_mono x1.dict.subset h.2.2⟩) hf
    obtain ⟨g2, x2, r2, c2⟩ := ih _ R.st g1 hf'
    set T := orRun38 H rs R.st with hT
    have e : orRun38 H (ab :: rs) st = (R.out :: T.1, T.2.1, R.cnt + T.2.2) := rfl
    rw [e]
    refine ⟨g2, x1.trans x2, List.Forall₂.cons (rep_mono x2.dict.subset r1) r2, ?_⟩
    simp only [List.length_cons]
    omega

public theorem orRun38_node_domain (H : ℕ) :
    ∀ (rs : List (ℕ × ℕ)) (st : PState), StOK38 H st → StOK38 H (orRun38 H rs st).2.1 := by
  intro rs
  induction rs with
  | nil => intro st hs; exact hs
  | cons ab rs ih =>
    intro st hs
    exact ih _ (orRec_node_domain38 H 0 ab.1 ab.2 st (nodeOK_root38 H) hs)

public theorem orRun38_nil (H : ℕ) (st : PState) : orRun38 H [] st = ([], st, 0) := rfl

public theorem outRows38_spec {d : List DEnt} {fr : ℕ} (wf : WF d fr) (H : ℕ) :
    ∀ (ids : List ℕ) (cols : List (ℕ → Bool)),
      List.Forall₂ (fun a v => Rep d H 0 a (blk v H 0)) ids cols →
      (outRows38 d H ids).1 = adjChg38 H cols ∧ (outRows38 d H ids).2 = descAll d H ids := by
  intro ids
  induction ids with
  | nil => intro cols hf; cases hf; simp [outRows38, adjChg38, descAll]
  | cons a t ih =>
    intro cols hf
    cases t with
    | nil =>
      rcases hf with _ | ⟨_, hf⟩
      cases hf
      simp [outRows38, adjChg38, descAll]
    | cons b rest =>
      obtain ⟨v, w, rest', rfl, hva, hwb, hrest⟩ : ∃ v w rest', cols = v :: w :: rest' ∧
          Rep d H 0 a (blk v H 0) ∧ Rep d H 0 b (blk w H 0) ∧
          List.Forall₂ (fun a v => Rep d H 0 a (blk v H 0)) rest rest' := by
        rcases hf with _ | ⟨hva, hf'⟩
        rcases hf' with _ | ⟨hwb, hrest⟩
        exact ⟨_, _, _, rfl, hva, hwb, hrest⟩
      obtain ⟨i1, i2⟩ := ih (w :: rest') (List.Forall₂.cons hwb hrest)
      obtain ⟨e, -⟩ := desc_spec wf H hva hwb
      have hc : (desc d H 0 a b).1 = chgRows H v w := by rw [e]; simp [chgRows]
      have e1 : outRows38 d H (a :: b :: rest) =
          ((desc d H 0 a b).1 :: (outRows38 d H (b :: rest)).1,
            (desc d H 0 a b).2 + (outRows38 d H (b :: rest)).2) := rfl
      rw [e1, hc, i1, i2]
      exact ⟨rfl, rfl⟩

theorem look38_spec {ids : List (ℕ × ℕ)} {Pr : ℕ → ℕ → Prop} (h : ∀ x ∈ ids, Pr x.1 x.2)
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
      have : look38 ((k, v) :: xs) c = look38 xs c := by
        simp only [look38, List.lookup, hk']
      rw [this]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simpa [hk] using hc)

public theorem denseOp38_spec {P : List Call} (q : DenseReq38) (A B : ℕ → ℕ → Bool) (st : PState)
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) (g : Good P st) :
    Good P (denseOp38 q st).st ∧ Ext st (denseOp38 q st).st ∧
    (denseOp38 q st).idsA.map Prod.fst = q.ordA ∧ (denseOp38 q st).idsB.map Prod.fst = q.ordB ∧
    (∀ x ∈ (denseOp38 q st).idsA, Rep (denseOp38 q st).st.dict q.H 0 x.2 (blk (A x.1) q.H 0)) ∧
    (∀ x ∈ (denseOp38 q st).idsB, Rep (denseOp38 q st).st.dict q.H 0 x.2 (blk (B x.1) q.H 0)) ∧
    (denseOp38 q st).reqs =
      q.ordU.map (fun c => (look38 (denseOp38 q st).idsA c, look38 (denseOp38 q st).idsB c)) ∧
    (denseOp38 q st).reqs.length = q.N ∧
    List.Forall₂ (fun ab c => Rep (denseOp38 q st).st.dict q.H 0 ab.1 (blk (A c) q.H 0) ∧
      Rep (denseOp38 q st).st.dict q.H 0 ab.2 (blk (B c) q.H 0)) (denseOp38 q st).reqs q.ordU ∧
    List.Forall₂ (fun u c => Rep (denseOp38 q st).st.dict q.H 0 u (blk (orV (A c) (B c)) q.H 0) ∧
      dec (denseOp38 q st).st.dict q.H 0 u = blk (orV (A c) (B c)) q.H 0)
      (denseOp38 q st).outs q.ordU ∧
    (denseOp38 q st).rows = adjChg38 q.H (zcol :: (ucols38 q A B ++ [zcol])) ∧
    (denseOp38 q st).workA ≤ q.N + 2 * q.H * q.evA.length ∧
    (denseOp38 q st).workB ≤ q.N + 2 * q.H * q.evB.length ∧
    (denseOp38 q st).workOr + 2 * st.cache.length ≤ q.N + 2 * (denseOp38 q st).st.cache.length ∧
    (denseOp38 q st).workDesc ≤ q.N + 2 + 2 * q.H * (2 * LU38 q.H (ucols38 q A B)) ∧
    (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr +
        (denseOp38 q st).workDesc + 2 * st.cache.length ≤
      4 * q.N + 2 + 2 * q.H * (q.evA.length + q.evB.length) +
        2 * q.H * (2 * LU38 q.H (ucols38 q A B)) + 2 * (denseOp38 q st).st.cache.length := by

  have lA : q.ordA.length = q.N := by simpa using hok.permA.length_eq
  have lB : q.ordB.length = q.N := by simpa using hok.permB.length_eq
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have memA : ∀ c ∈ q.ordU, c ∈ q.ordA := fun c hc =>
    hok.permA.mem_iff.2 (hok.permU.mem_iff.1 hc)
  have memB : ∀ c ∈ q.ordU, c ∈ q.ordB := fun c hc =>
    hok.permB.mem_iff.2 (hok.permU.mem_iff.1 hc)

  obtain ⟨wA, xA, cA, fA, rA, nA⟩ := srcIds38_spec q.H q.evA A q.ordA 0 0 st g.wf
    (by rw [pre_zero]; exact rep_zcol _ _)
    (fun j hj i hi => by rw [Nat.zero_add]; exact hok.evA j hj i hi)
  set sA := srcIds38 q.H q.evA 0 q.ordA 0 st with hsA

  obtain ⟨wB, xB, cB, fB, rB, nB⟩ := srcIds38_spec q.H q.evB B q.ordB 0 0 sA.2.1 wA
    (by rw [pre_zero]; exact rep_zcol _ _)
    (fun j hj i hi => by rw [Nat.zero_add]; exact hok.evB j hj i hi)
  set sB := srcIds38 q.H q.evB 0 q.ordB 0 sA.2.1 with hsB
  have gB : Good P sB.2.1 := good_of_dict' g wB (xA.trans xB).dict.subset (cB.trans cA)

  set reqs := q.ordU.map (fun c => (look38 sA.1 c, look38 sB.1 c)) with hreqs
  have hreqA : ∀ c ∈ q.ordU, Rep sB.2.1.dict q.H 0 (look38 sA.1 c) (blk (A c) q.H 0) :=
    fun c hc => look38_spec (Pr := fun c a => Rep sB.2.1.dict q.H 0 a (blk (A c) q.H 0))
      (fun x hx => rep_mono xB.dict.subset (rA x hx)) (by rw [fA]; exact memA c hc)
  have hreqB : ∀ c ∈ q.ordU, Rep sB.2.1.dict q.H 0 (look38 sB.1 c) (blk (B c) q.H 0) :=
    fun c hc => look38_spec (Pr := fun c a => Rep sB.2.1.dict q.H 0 a (blk (B c) q.H 0))
      rB (by rw [fB]; exact memB c hc)
  have hf : List.Forall₂ (fun ab (q' : Call) => q' ∈ P ∧ Rep sB.2.1.dict q.H 0 ab.1
      (blk q'.v q.H 0) ∧ Rep sB.2.1.dict q.H 0 ab.2 (blk q'.w q.H 0)) reqs (calls38 q A B) := by
    rw [hreqs, calls38, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun c hc => ⟨hP c hc, hreqA c hc, hreqB c hc⟩

  obtain ⟨gO, xO, rO, cO⟩ := orRun38_spec q.H reqs (calls38 q A B) sB.2.1 gB hf
  set o := orRun38 q.H reqs sB.2.1 with ho
  have xAll : Ext st o.2.1 := (xA.trans xB).trans xO
  have rO' : List.Forall₂ (fun u c => Rep o.2.1.dict q.H 0 u (blk (orV (A c) (B c)) q.H 0))
      o.1 q.ordU := by
    rw [calls38, List.forall₂_map_right_iff] at rO
    exact rO
  have lO : o.1.length = q.N := by rw [rO'.length_eq, lU]

  have hcols : List.Forall₂ (fun a v => Rep o.2.1.dict q.H 0 a (blk v q.H 0))
      (0 :: (o.1 ++ [0])) (zcol :: (ucols38 q A B ++ [zcol])) := by
    refine List.Forall₂.cons (rep_zcol _ _) (List.rel_append ?_ ?_)
    · rw [ucols38, List.forall₂_map_right_iff]; exact rO'
    · exact List.Forall₂.cons (rep_zcol _ _) List.Forall₂.nil
  obtain ⟨eR, eV⟩ := outRows38_spec gO.wf q.H _ _ hcols
  have hD := descAll_le gO.wf q.H _ _ hcols
  rw [hamAll_sentinel_eq_two_LU38] at hD
  simp only [List.length_cons, List.length_append, List.length_nil, lO] at hD

  have wA' : sA.2.2 ≤ q.N + 2 * q.H * q.evA.length := by
    have := Nat.mul_le_mul_left (2 * q.H)
      (List.countP_le_length (p := fun e : ℕ × ℕ => decide (0 ≤ e.1 ∧ e.1 < 0 + q.ordA.length))
        (l := q.evA))
    rw [lA] at nA this; omega
  have wB' : sB.2.2 ≤ q.N + 2 * q.H * q.evB.length := by
    have := Nat.mul_le_mul_left (2 * q.H)
      (List.countP_le_length (p := fun e : ℕ × ℕ => decide (0 ≤ e.1 ∧ e.1 < 0 + q.ordB.length))
        (l := q.evB))
    rw [lB] at nB this; omega
  have cO' : o.2.2 + 2 * st.cache.length ≤ q.N + 2 * o.2.1.cache.length := by
    have hl : reqs.length = q.N := by rw [hreqs, List.length_map, lU]
    rw [cB, cA, hl] at cO; exact cO
  have wD : (outRows38 o.2.1.dict q.H (0 :: (o.1 ++ [0]))).2 ≤
      q.N + 2 + 2 * q.H * (2 * LU38 q.H (ucols38 q A B)) := by rw [eV]; omega
  refine ⟨gO, xAll, fA, fB, fun x hx => rep_mono (xB.trans xO).dict.subset (rA x hx),
    fun x hx => rep_mono xO.dict.subset (rB x hx), rfl, by simp [denseOp38, lU], ?_, ?_, eR,
    wA', wB', cO', wD, ?_⟩
  · show List.Forall₂ _ reqs q.ordU
    rw [hreqs, List.forall₂_map_left_iff, List.forall₂_same]
    exact fun c hc => ⟨rep_mono xO.dict.subset (hreqA c hc), rep_mono xO.dict.subset (hreqB c hc)⟩
  · show List.Forall₂ _ o.1 q.ordU
    exact rO'.imp (fun _ _ h => ⟨h, dec_of_rep gO.wf _ h⟩)
  · show sA.2.2 + sB.2.2 + o.2.2 + (outRows38 o.2.1.dict q.H (0 :: (o.1 ++ [0]))).2 +
      2 * st.cache.length ≤ _
    have : 2 * q.H * (q.evA.length + q.evB.length) =
        2 * q.H * q.evA.length + 2 * q.H * q.evB.length := by ring
    have hr : (denseOp38 q st).st.cache.length = o.2.1.cache.length := rfl
    rw [hr]
    omega

public theorem denseOp38_work_le {P : List Call} (q : DenseReq38) (A B : ℕ → ℕ → Bool)
    (st : PState) (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    (g : Good P st) :
    (denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr +
        (denseOp38 q st).workDesc + 2 * st.cache.length ≤
      4 * (q.N + 1 + (1 + 2 * q.H) * (q.evA.length + q.evB.length) +
        (1 + 2 * q.H) * (2 * LU38 q.H (ucols38 q A B))) + 2 * (denseOp38 q st).st.cache.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := denseOp38_spec q A B st hok hP g
  set E := q.evA.length + q.evB.length
  set L := 2 * LU38 q.H (ucols38 q A B)
  have e1 : (1 + 2 * q.H) * E = E + 2 * q.H * E := by ring
  have e2 : (1 + 2 * q.H) * L = L + 2 * q.H * L := by ring
  omega

public theorem denseOp38_node_domain (q : DenseReq38) (st : PState) (hs : StOK38 q.H st) :
    StOK38 q.H (denseOp38 q st).st :=
  orRun38_node_domain q.H _ _ (srcIds38_node_domain q.H q.evB q.ordB 0 0 _
    (srcIds38_node_domain q.H q.evA q.ordA 0 0 st hs))

@[expose] public def A1 : ℕ → ℕ → Bool :=
  fun c i => (c == 0 && i == 0) || (c == 1 && i == 1) || (c == 3 && i == 0)

@[expose] public def B1 : ℕ → ℕ → Bool :=
  fun c i => (c == 0 && i == 1) || (c == 1 && i == 0) || (c == 3 && i == 2)

@[expose] public def A2 : ℕ → ℕ → Bool :=
  fun c i => (c == 0 && i == 0) || (c == 1 && i == 1) || (c == 2 && i == 0) || (c == 3 && i == 0)

@[expose] public def req1 : DenseReq38 :=
  ⟨2, 4, [0, 2, 1, 3], [1, 3, 0, 2], [0, 1, 2, 3],
    [(0, 0), (1, 0), (2, 1), (3, 1), (3, 0)], [(0, 0), (1, 0), (1, 2), (2, 2), (2, 1), (3, 1)]⟩

@[expose] public def req2 : DenseReq38 :=
  ⟨2, 4, [3, 1, 0, 2], [2, 0, 3, 1], [2, 3, 1, 0],
    [(0, 0), (1, 0), (1, 1), (2, 1), (2, 0)], [(1, 1), (2, 1), (2, 2), (3, 2), (3, 0)]⟩

@[expose] public def r1 : DenseRes38 := denseOp38 req1 PState.empty

@[expose] public def r2 : DenseRes38 := denseOp38 req2 r1.st

@[expose] public def r3 : DenseRes38 := denseOp38 req2 r2.st

@[expose] public def P12 : List Call := calls38 req1 A1 B1 ++ calls38 req2 A2 B1

public theorem req1_ok : ReqOK38 req1 A1 B1 := ⟨by decide, by decide, by decide, by decide, by decide⟩
public theorem req2_ok : ReqOK38 req2 A2 B1 := ⟨by decide, by decide, by decide, by decide, by decide⟩

public theorem round1_spec : Good P12 r1.st ∧
    List.Forall₂ (fun u c => dec r1.st.dict 2 0 u = blk (orV (A1 c) (B1 c)) 2 0) r1.outs req1.ordU ∧
    r1.rows = adjChg38 2 (zcol :: (ucols38 req1 A1 B1 ++ [zcol])) ∧
    r1.workOr + 2 * PState.empty.cache.length ≤ 4 + 2 * r1.st.cache.length := by
  obtain ⟨g, -, -, -, -, -, -, -, -, hout, hrows, -, -, hor, -, -⟩ :=
    denseOp38_spec (P := P12) req1 A1 B1 PState.empty req1_ok
      (fun c hc => List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)) (PState.empty_good _)
  exact ⟨g, hout.imp (fun _ _ h => h.2), hrows, hor⟩

set_option maxRecDepth 100000 in

public theorem round2_spec : Good P12 r2.st ∧ Ext r1.st r2.st ∧
    List.Forall₂ (fun u c => dec r2.st.dict 2 0 u = blk (orV (A2 c) (B1 c)) 2 0) r2.outs req2.ordU ∧
    r2.rows = adjChg38 2 (zcol :: (ucols38 req2 A2 B1 ++ [zcol])) ∧
    r2.workOr + 2 * r1.st.cache.length ≤ 4 + 2 * r2.st.cache.length := by
  obtain ⟨g, x, -, -, -, -, -, -, -, hout, hrows, -, -, hor, -, -⟩ :=
    denseOp38_spec (P := P12) req2 A2 B1 r1.st req2_ok
      (fun c hc => List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)) round1_spec.1
  exact ⟨g, x, hout.imp (fun _ _ h => h.2), hrows, hor⟩

public theorem two_round_outputs :
    r1.outs = [8, 8, 0, 9] ∧
    r1.outs.map (dec r1.st.dict 2 0) =
      [[true, true, false, false], [true, true, false, false], [false, false, false, false],
        [true, false, true, false]] ∧
    r1.rows = [[0, 1], [], [0, 1], [0, 2], [0, 2]] ∧
    r2.outs = [2, 9, 8, 8] ∧
    r2.outs.map (dec r2.st.dict 2 0) =
      [[true, false, false, false], [true, false, true, false], [true, true, false, false],
        [true, true, false, false]] ∧
    r2.rows = [[0], [2], [1, 2], [], [0, 1]] := by
  decide

public theorem two_round_alignment :
    r1.reqs = [(2, 4), (4, 2), (0, 0), (2, 6)] ∧ (2, 4) ≠ (4, 2) ∧
    r1.outs.getD 0 0 = r1.outs.getD 1 0 ∧
    req1.ordA ≠ req1.ordB ∧ req1.ordA ≠ req1.ordU ∧ req1.ordB ≠ req1.ordU ∧
    req2.ordA ≠ req2.ordB ∧ req2.ordA ≠ req2.ordU ∧ req2.ordB ≠ req2.ordU ∧
    (r1.idsA.map Prod.snd).zip (r1.idsB.map Prod.snd) = [(2, 2), (0, 6), (4, 4), (2, 0)] ∧
    (r1.idsA.map Prod.snd).zip (r1.idsB.map Prod.snd) ≠ r1.reqs := by
  decide

public theorem two_round_cache :
    r2.reqs = [(2, 0), (2, 6), (4, 2), (2, 4)] ∧
    cLook 2 0 2 6 r1.st.cache = some 9 ∧ cLook 2 0 4 2 r1.st.cache = some 8 ∧
    cLook 2 0 2 4 r1.st.cache = some 8 ∧
    cLook 2 0 2 0 r1.st.cache = none ∧ cLook 2 0 2 0 r2.st.cache = some 2 ∧
    r1.st.cache.length = 19 ∧ r2.st.cache.length = 20 ∧
    r1.st.dict.length = 9 ∧ r2.st.dict.length = 9 ∧
    cLook 2 0 0 0 r1.st.cache = some 0 ∧ cLook 2 0 0 0 PState.empty.cache = none ∧
    cLook 2 0 0 0 r2.st.cache = some 0 ∧ cLook 2 0 1 1 r2.st.cache = none ∧
    r1.workA = 20 ∧ r1.workB = 24 ∧ r1.workOr = 24 ∧ r1.workDesc = 25 ∧
    r2.workA = 16 ∧ r2.workB = 20 ∧ r2.workOr = 6 ∧ r2.workDesc = 23 := by
  decide

public theorem two_round_padding :
    realEntries38 [0, 1, 2] r1.st = 18 ∧ padEntries38 [0, 1, 2] r1.st = 1 ∧
    realEntries38 [0, 1, 2] r2.st = 19 ∧ padEntries38 [0, 1, 2] r2.st = 1 ∧
    padEntries38 [0, 1, 2] r2.st ≤ 2 ^ (2 + 1) - 1 ∧
    r2.workOr + 2 * realEntries38 [0, 1, 2] r1.st ≤
      r2.reqs.length + 2 * realEntries38 [0, 1, 2] r2.st + 2 * (2 ^ (2 + 1) - 1) ∧
    StOK38 2 r2.st := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact denseOp38_node_domain req2 r1.st (denseOp38_node_domain req1 _ (stOK_empty38 2))

set_option maxRecDepth 100000 in

public theorem control_repeat :
    r3.st.cache.length = r2.st.cache.length ∧ r3.st.dict.length = r2.st.dict.length ∧
    r3.outs = r2.outs ∧ r3.rows = r2.rows ∧ r3.workOr = 4 := by
  decide

@[expose] public def reqE : DenseReq38 := ⟨2, 0, [], [], [], [], []⟩

public theorem control_empty (st : PState) :
    (denseOp38 reqE st).reqs = [] ∧ (denseOp38 reqE st).workOr = 0 ∧
    (denseOp38 reqE st).workA = 0 ∧ (denseOp38 reqE st).workB = 0 ∧
    (denseOp38 reqE st).st = st ∧ (denseOp38 reqE st).rows = [[]] ∧
    (denseOp38 reqE st).workDesc = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in

public theorem control_id_scope :
    dec r2.st.dict 0 0 1 = [true] ∧ dec r2.st.dict 1 0 1 = [true, false] ∧
    dec r2.st.dict 1 1 5 = [true, false] ∧ dec r2.st.dict 2 0 2 = [true, false, false, false] ∧
    dec r2.st.dict 1 0 3 = [false, true] := by
  decide

@[expose] public def reqF : DenseReq38 := ⟨2, 1, [0], [0], [0], [], []⟩

@[expose] public def AF : ℕ → ℕ → Bool := fun _ _ => false

public theorem reqF_ok : ReqOK38 reqF AF AF := ⟨by decide, by decide, by decide, by decide, by decide⟩

public theorem control_all_false :
    (denseOp38 reqF PState.empty).reqs = [(0, 0)] ∧ (denseOp38 reqF PState.empty).outs = [0] ∧
    (denseOp38 reqF PState.empty).st.cache.length = 7 ∧
    realEntries38 [0] (denseOp38 reqF PState.empty).st = 3 ∧
    padEntries38 [0] (denseOp38 reqF PState.empty).st = 4 ∧
    (denseOp38 reqF PState.empty).rows = [[], []] := by
  decide

@[expose] public def reqR : DenseReq38 := ⟨1, 2, [0, 1], [1, 0], [0, 1], [(0, 0), (1, 0)], [(1, 0)]⟩

@[expose] public def AR : ℕ → ℕ → Bool := fun c i => c == 0 && i == 0

public theorem reqR_ok : ReqOK38 reqR AR AR := ⟨by decide, by decide, by decide, by decide, by decide⟩

@[expose] public def rR : DenseRes38 := denseOp38 reqR PState.empty

public theorem control_reversed_B :
    rR.reqs = [(1, 1), (0, 0)] ∧ rR.outs = [1, 0] ∧
    rR.outs.map (dec rR.st.dict 1 0) = [[true, false], [false, false]] ∧
    rR.rows = [[0], [0], []] ∧
    (rR.idsA.map Prod.snd).zip (rR.idsB.map Prod.snd) = [(1, 0), (0, 1)] ∧
    (orRun38 1 ((rR.idsA.map Prod.snd).zip (rR.idsB.map Prod.snd)) rR.st).1.map
      (dec (orRun38 1 ((rR.idsA.map Prod.snd).zip (rR.idsB.map Prod.snd)) rR.st).2.1.dict 1 0) =
      [[true, false], [true, false]] := by
  decide

public theorem control_same_position :
    evRows req1.evA 3 = [1, 0] ∧ evRows req1.evB 1 = [0, 2] ∧ evRows req1.evB 2 = [2, 1] ∧
    r1.idsA.length = 4 ∧ r1.idsB.length = 4 ∧ r1.reqs.length = 4 ∧
    r1.reqs.map (fun ab => (dec r1.st.dict 2 0 ab.1, dec r1.st.dict 2 0 ab.2)) =
      req1.ordU.map (fun c => (blk (A1 c) 2 0, blk (B1 c) 2 0)) ∧
    r2.reqs.map (fun ab => (dec r2.st.dict 2 0 ab.1, dec r2.st.dict 2 0 ab.2)) =
      req2.ordU.map (fun c => (blk (A2 c) 2 0, blk (B1 c) 2 0)) := by
  decide

end BeyondImp038DenseOp

#print axioms BeyondImp038DenseOp.hamAll_sentinel_eq_two_LU38
#print axioms BeyondImp038DenseOp.srcIds38_spec
#print axioms BeyondImp038DenseOp.orRun38_spec
#print axioms BeyondImp038DenseOp.outRows38_spec
#print axioms BeyondImp038DenseOp.denseOp38_spec
#print axioms BeyondImp038DenseOp.denseOp38_work_le
#print axioms BeyondImp038DenseOp.denseOp38_node_domain
#print axioms BeyondImp038DenseOp.round1_spec
#print axioms BeyondImp038DenseOp.round2_spec
#print axioms BeyondImp038DenseOp.two_round_outputs
#print axioms BeyondImp038DenseOp.two_round_alignment
#print axioms BeyondImp038DenseOp.two_round_cache
#print axioms BeyondImp038DenseOp.two_round_padding
#print axioms BeyondImp038DenseOp.control_repeat
#print axioms BeyondImp038DenseOp.control_empty
#print axioms BeyondImp038DenseOp.control_id_scope
#print axioms BeyondImp038DenseOp.control_all_false
#print axioms BeyondImp038DenseOp.control_reversed_B
#print axioms BeyondImp038DenseOp.control_same_position
