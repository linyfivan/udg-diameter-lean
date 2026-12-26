module

public import BeyondImp038DynamicOpAudit
public import BeyondImp038CapacityAudit
public import BeyondImp038PotentialBridgeAudit
public import BeyondImp038DenseChargeAudit
public import BeyondImp037LoopAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DenseCallSpec

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge

variable {n : ℕ}

@[expose] public def nsH38 (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

@[expose] public def radii38 (ctx : Section74Context n) : Finset ℤ :=
  Finset.univ.image fun j : Fin ctx.rounds ↦ ctx.radius j

@[expose] public noncomputable def nsCalls38 (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (p : Fin L.count) (g : Fin L.G) : List Call :=
  allowedCalls38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
    (radii38 ctx) (pieceGround74 ctx L p)

@[expose] public def nsPot38 (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G) (st : PState) : ℕ :=
  realEntries38 (groupRows L p g) st

@[expose] public def potCoef38 (cp a n : ℕ) : ℕ := cp * (nsH38 n + 1) ^ a

@[expose] public noncomputable def denseBase38 (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : ℕ :=
  cg * (nsH38 n + 1) ^ 2 * (1 + n + denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g +
    denseLU38 ctx L u j t p g)

public structure NsGhost38 where
  st : PState
  cD : ℕ
  cC : ℕ
  Q : ℕ
  a : ℕ

public abbrev CacheFamily38 := ℕ → ℕ → NsGhost38

@[expose] public def CacheFamily38.init : CacheFamily38 := fun _ _ ↦ ⟨PState.empty, 1, 1, 0, 0⟩

@[expose] public def NsPhys38 (n t g : ℕ) (s : NsGhost38) (m : Mem (wordWidth 96 n)) : Prop :=
  DictRep38 (nsDictS38 n t g (keyBits38 n)) m s.st s.cD s.cC ∧
    ∀ r < 2 ^ nsH38 n, Holds m (nsV38 n t g + r) 0

public structure NsGhostOK38 (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (g : Fin L.G) (s : NsGhost38) : Prop where
  bud : NsBudget38 (keyBits38 n) s.Q s.cD s.cC s.st
  life : s.Q ≤ 3 * s.a * visitBound38 (zz38 n) (nsH38 n)
  stok : StOK38 (nsH38 n) s.st
  good : ∀ p, g ∈ q5PieceGroups L p → Good (nsCalls38 ctx L t p g) s.st

public structure CacheFamilyOK38 (ctx : Section74Context n) (L : StaticData74 n) (F : CacheFamily38)
    (m : Mem (wordWidth 96 n)) : Prop where
  n32 : 32 ≤ n
  sig : ctx.σ ≤ 36
  grp : L.G ≤ zz38 n
  ghost : ∀ (t : Fin ctx.σ) (g : Fin L.G), DenseGrp L ctx.Δ g → NsGhostOK38 ctx L t g (F t g)
  phys : ∀ (t : Fin ctx.σ) (g : Fin L.G), DenseGrp L ctx.Δ g → NsPhys38 n t g (F t g) m

@[expose] public def CacheFamilyExt38 (F F' : CacheFamily38) (t g : ℕ) : Prop :=
  ∃ q : DenseReq38, (F' t g).st = (denseOp38 q (F t g).st).st ∧
    (F' t g).Q = (F t g).Q + 3 * ((denseOp38 q (F t g).st).workA +
      (denseOp38 q (F t g).st).workB + (denseOp38 q (F t g).st).workOr) ∧
    (F' t g).a = (F t g).a + 1

@[expose] public def OtherNamespacesUnchanged38 (F F' : CacheFamily38) (t g : ℕ) : Prop :=
  ∀ t' g', (t', g') ≠ (t, g) → F' t' g' = F t' g'

@[expose] public def DenseSources38 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ)) :
    Prop :=
  (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative (t : ℕ)) v) (crow v)) ∧
  (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordS33 ctx u j t) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))

public noncomputable abbrev hB38 (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : Finset (Fin n) :=
  hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)

public structure DenseCallPre38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ))
    (g : Fin L.G) (F : CacheFamily38) (m : Mem (wordWidth 96 n)) : Prop where
  pre : BatchPre37 Ready ctx L padS u j t p crow rowB m
  src : DenseSources38 ctx L u j t p crow rowB
  hp : p ∈ selected35 ctx L
  ht : 0 < (t : ℕ)
  hΔ : ctx.Δ ^ 2 ≤ n
  c181 : Holds m 181 g
  hg : DenseGrp L ctx.Δ g
  own : g ∈ q5PieceGroups L p
  hne : (hB38 ctx L j t p g).Nonempty
  scan : ScanOut36 L p (hB38 ctx L j t p g) m
  cache : CacheFamilyOK38 ctx L F m
  calls : (F t g).a ≤ 5 * zz38 n

@[expose] public def denseUnionWrites38 (n t g a : ℕ) : Prop :=
  batch36Writes n a ∨ InNs38 n t g a ∨ InHeader38 n a ∨ InWs38 n a

@[expose] public def DenseUnionSpec38 (prog : Stmt) (cg cp a : ℕ) : Prop :=
  ∀ {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ}, BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)},
    DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m →
    MemSpec prog m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyExt38 F F' t g ∧ CacheFamilyOK38 ctx L F' m' ∧
      OtherNamespacesUnchanged38 F F' t g ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hB38 ctx L j t p g) (cumRows36 ctx L u j t p))) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Holds m' 181 g ∧
      FrameOn (denseUnionWrites38 n t g) m m' ∧
      k + potCoef38 cp a n * nsPot38 L p g (F t g).st ≤
        denseBase38 cg ctx L u j t p g + potCoef38 cp a n * nsPot38 L p g (F' t g).st

@[expose] public def DenseUnionTarget38 (cg cp a : ℕ) : Prop :=
  ∃ prog : Stmt, prog.RealFree = true ∧ DenseUnionSpec38 prog cg cp a

public theorem candFrame38_low {a : ℕ} (h : batch36Writes n a ∨ acc36W n a) :
    a < segBase n arenaSeg38 := by
  have hr : round31Writes n a := type36PortWrites_round31 n a (by
    unfold type36PortWrites
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
  by_contra hc
  exact (arena38_not_037 (n := n) (by omega)).2.1 hr

public theorem scratch38_in_frame {t g a : ℕ} (h : a < 176 ∨ (256 ≤ a ∧ a < seg n)) :
    denseUnionWrites38 n t g a := by
  have e : cstackBase = 256 := rfl
  refine Or.inl (Or.inr (Or.inl ?_))
  unfold build33Writes
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)

public theorem caller38_off_frame {t g a : ℕ} :
    ((176 ≤ a ∧ a < 185) ∨ (sv36 n ≤ a ∧ a < sv36 n + 3)) → ¬ denseUnionWrites38 n t g a := by
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  have eS := (sv36_eq n).1
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  intro h w
  rcases w with w | w | w | w
  · rcases h with h | h
    · exact (ctl36_off n a h.1 h.2).1 w
    · exact sv36_off n a (Or.inl w) h
  all_goals
    rcases h with h | h <;>
    first
    | (unfold InNs38 nsBase38 at w; omega)
    | (unfold InHeader38 at w; omega)
    | (unfold InWs38 wsBase38 at w; rw [show segBase n wsSeg38 = 38 * seg n from rfl] at w; omega)

public theorem CacheFamilyOK38.idx {ctx : Section74Context n} {L : StaticData74 n} {F : CacheFamily38}
    {m : Mem (wordWidth 96 n)} (h : CacheFamilyOK38 ctx L F m) (t : Fin ctx.σ) (g : Fin L.G) :
    (t : ℕ) < 36 ∧ (g : ℕ) < zz38 n := ⟨by have := t.isLt; have := h.sig; omega,
  by have := g.isLt; have := h.grp; omega⟩

public theorem nsPhys38_frame {t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) {s : NsGhost38}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : NsPhys38 n t g s m) (F : FrameOn W m m')
    (off : ∀ a, InNs38 n t g a → ¬ W a) : NsPhys38 n t g s m' := by
  have hb := (nsHyp38_sat hn).1
  refine ⟨dictRep38_congrNs (nsDictS38_ok hn ht hg hb) h.1 fun a fa ho ↦
    F a fa (off a (nsSOwned38_inNs hn ht hg hb.2 ho)), fun r hr ↦ ?_⟩
  have hin : InNs38 n t g (nsV38 n t g + r) := by
    obtain ⟨-, h2, -⟩ := zz38_basic n (le_refl (Nat.clog 2 (n + 2)))
    obtain ⟨z, -⟩ := zz38_facts hn
    have : zz38 n ≤ stride38 n := by
      unfold stride38; exact Nat.le_self_pow (by norm_num) _
    unfold InNs38 nsV38
    unfold nsH38 at hr
    omega
  exact holds_frame F (h.2 r hr) (inNs38_arena hn ht hg hin).2.2.1 (off _ hin)

public theorem cacheFamilyOK38_frame_low {ctx : Section74Context n} {L : StaticData74 n}
    {F : CacheFamily38} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : CacheFamilyOK38 ctx L F m) (Fr : FrameOn W m m')
    (low : ∀ a, W a → a < segBase n arenaSeg38) : CacheFamilyOK38 ctx L F m' := by
  refine ⟨h.n32, h.sig, h.grp, h.ghost, fun t g hd ↦ ?_⟩
  obtain ⟨ht, hg⟩ := h.idx t g
  refine nsPhys38_frame h.n32 ht hg (h.phys t g hd) Fr fun a ha hw ↦ ?_
  have := (inNs38_arena h.n32 ht hg ha).1
  have := low a hw
  omega

public theorem cacheFamilyOK38_update {ctx : Section74Context n} {L : StaticData74 n}
    {F F' : CacheFamily38} {m m' : Mem (wordWidth 96 n)} {t : Fin ctx.σ} {g : Fin L.G}
    (h : CacheFamilyOK38 ctx L F m) (Fr : FrameOn (denseUnionWrites38 n t g) m m')
    (un : OtherNamespacesUnchanged38 F F' t g) (gh : NsGhostOK38 ctx L t g (F' t g))
    (ph : NsPhys38 n t g (F' t g) m') : CacheFamilyOK38 ctx L F' m' := by
  have hn := h.n32
  refine ⟨hn, h.sig, h.grp, fun t' g' hd ↦ ?_, fun t' g' hd ↦ ?_⟩
  · by_cases e : ((t' : ℕ), (g' : ℕ)) = ((t : ℕ), (g : ℕ))
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have : t' = t := Fin.ext e1
      have : g' = g := Fin.ext e2
      subst t' g'; exact gh
    · rw [un _ _ e]; exact h.ghost t' g' hd
  · by_cases e : ((t' : ℕ), (g' : ℕ)) = ((t : ℕ), (g : ℕ))
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have : t' = t := Fin.ext e1
      have : g' = g := Fin.ext e2
      subst t' g'; exact ph
    · rw [un _ _ e]
      obtain ⟨ht', hg'⟩ := h.idx t' g'
      obtain ⟨-, hg⟩ := h.idx t g
      refine nsPhys38_frame hn ht' hg' (h.phys t' g' hd) Fr fun a ha hw ↦ ?_
      obtain ⟨lo, -, -, nh, nw, -⟩ := inNs38_arena hn ht' hg' ha
      rcases hw with hw | hw | hw | hw
      · have := candFrame38_low (Or.inl hw : batch36Writes n a ∨ acc36W n a); omega
      · obtain ⟨e1, e2⟩ := inNs38_unique hg hg' hw ha
        exact e (Prod.ext e1.symm e2.symm)
      · exact nh hw
      · exact nw hw

public theorem hB38_sub_groupSites (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) :
    hB38 ctx L j t p g ⊆ groupSites L p g := by
  intro v hv
  have hP := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) hv
  have hbd := not_bd_of_mem_hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p hv
  have hb := ((mem_hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p).1 hv).2
  rw [batchOf_eq_some_iff] at hb
  unfold groupSites
  exact Finset.mem_filter.2 ⟨hP, hbd, hb.2⟩

public theorem q5_owner_unique38 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {g : Fin L.G} {p p' : Fin L.count} (h : g ∈ q5PieceGroups L p)
    (h' : g ∈ q5PieceGroups L p') : p' = p := by
  obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
  exact ((mem_q5PieceGroups hv p' g).1 h' v hg).symm.trans hp

public theorem nsGhostOK38_init (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (g : Fin L.G) : NsGhostOK38 ctx L t g (CacheFamily38.init t g) :=
  ⟨nsBudget38_init _, by simp [CacheFamily38.init], stOK_empty38 _,
    fun _ _ ↦ PState.empty_good _⟩

public theorem nsGhostOK38_step {ctx : Section74Context n} {L : StaticData74 n} (hn : 32 ≤ n)
    (hv : L.Valid ctx.point ctx.Δ) {t : Fin ctx.σ} {g : Fin L.G} {p : Fin L.count}
    (own : g ∈ q5PieceGroups L p) {s : NsGhost38} (ok : NsGhostOK38 ctx L t g s)
    (ha : s.a ≤ 5 * zz38 n) {q : DenseReq38} (hH : q.H = nsH38 n) (hN : q.N ≤ zz38 n)
    (hE : q.evA.length + q.evB.length ≤ 4 * zz38 n ^ 2) {A B : ℕ → ℕ → Bool}
    (hok : ReqOK38 q A B) (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ nsCalls38 ctx L t p g)
    {cD' cC' : ℕ}
    (bud' : NsBudget38 (keyBits38 n) (s.Q + 3 * ((denseOp38 q s.st).workA +
      (denseOp38 q s.st).workB + (denseOp38 q s.st).workOr)) cD' cC' (denseOp38 q s.st).st) :
    s.Q + 3 * ((denseOp38 q s.st).workA + (denseOp38 q s.st).workB +
        (denseOp38 q s.st).workOr) ≤ 3 * zz38 n ^ 6 ∧
      NsGhostOK38 ctx L t g ⟨(denseOp38 q s.st).st, cD', cC', s.Q + 3 * ((denseOp38 q s.st).workA +
        (denseOp38 q s.st).workB + (denseOp38 q s.st).workOr), s.a + 1⟩ := by
  have good := ok.good p own
  have hH' : q.H ≤ Nat.clog 2 (n + 2) := by rw [hH]; rfl
  obtain ⟨c1, c2⟩ := denseOp38_cumulative38 hn hN hH' hE hok hP good ok.life ha
  refine ⟨c1, bud', c2, ?_, fun p' h' ↦ ?_⟩
  · have := denseOp38_node_domain q s.st (by rw [hH]; exact ok.stok)
    rw [hH] at this; exact this
  · rw [q5_owner_unique38 hv own h']
    exact (denseOp38_spec q A B s.st hok hP good).1

public theorem denseCallPre38_ns
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    32 ≤ n ∧ (t : ℕ) < 36 ∧ (g : ℕ) < zz38 n ∧ NsBits38 n (keyBits38 n) ∧
      nsH38 n ≤ Nat.clog 2 (n + 2) ∧
      DictRep38 (nsDictS38 n t g (keyBits38 n)) m (F t g).st (F t g).cD (F t g).cC ∧
      NsBudget38 (keyBits38 n) (F t g).Q (F t g).cD (F t g).cC (F t g).st ∧
      Good (nsCalls38 ctx L t p g) (F t g).st ∧
      (∀ r < 2 ^ nsH38 n, Holds m (nsV38 n t g + r) 0) ∧ StOK38 (nsH38 n) (F t g).st ∧
      L.Valid ctx.point ctx.Δ := by
  have c := pre.cache
  obtain ⟨ht, hg⟩ := c.idx t g
  have gh := c.ghost t g pre.hg
  have ph := c.phys t g pre.hg
  exact ⟨c.n32, ht, hg, (nsHyp38_sat c.n32).1, le_rfl, ph.1, gh.bud, gh.good p pre.own, ph.2,
    gh.stok, pre.pre.cur.keep.static.valid⟩

public theorem potCoef38_covers (n : ℕ) : 4 * (2100 * keyBits38 n + 960) ≤ potCoef38 62640 1 n := by
  unfold potCoef38 keyBits38 nsH38
  rw [pow_one]
  omega

set_option maxHeartbeats 1000000 in

public theorem denseCand38_spec {prog : Stmt} {cg cp a : ℕ} (hs : DenseUnionSpec38 prog cg cp a)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n) :
    MemSpec (.seq prog acc36Append) m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyExt38 F F' t g ∧ CacheFamilyOK38 ctx L F' m' ∧
      OtherNamespacesUnchanged38 F F' t g ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hB38 ctx L j t p g) (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 g ∧
      FrameOn (fun x ↦ denseUnionWrites38 n t g x ∨ acc36W n x) m m' ∧
      k + potCoef38 cp a n * nsPot38 L p g (F t g).st ≤
        denseBase38 cg ctx L u j t p g +
          (50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
            104 * (L.piece p).card + 80) +
          potCoef38 cp a n * nsPot38 L p g (F' t g).st := by
  set I := hB38 ctx L j t p g with hI
  set U := cumRows36 ctx L u j t p with hU
  have st := pre.pre.cur.keep.static
  have hv := st.valid
  obtain ⟨e8, e9, eB, -, -, -, -⟩ := acc36_lay n
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  have hIP : I ⊆ L.piece p := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
  have off : ∀ v ∈ L.piece p, v ∉ I → restr36 I U v = [] := fun v _ hv ↦ by
    unfold restr36; simp [hv]
  have on : ∀ v ∈ I, restr36 I U v = U v := fun v hv ↦ by unfold restr36; simp [hv]
  refine MemSpec.bind (hs hbfs pre) ?_
  rintro k₁ m₁ ⟨F', ext, ok₁, un, l8, pre₁, g₁, F₁, hk₁⟩
  have acc₁ := acc.of_frame F₁ (by omega) fun x lo hi w ↦ by
    rcases w with w | w | w | w
    · exact (batch36Writes_off n x w).2.1 ⟨by omega, by omega⟩
    · have := (inNs38_arena ok₁.n32 (ok₁.idx t g).1 (ok₁.idx t g).2 w).1; omega
    · unfold InHeader38 at w; omega
    · unfold InWs38 wsBase38 at w; omega
  have rb := runsBefore_pieceRows74 hv p (restr36 I U)
  have sl := sum_len_batch36 hIP off on
  have len := L.pieceRows74_length p (restr36 I U)
  refine MemSpec.mono (acc36Append_spec pre₁.cur.keep.static p pre₁.c178 len l8 acc₁
    (by rw [rb, sl]; omega)) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, -, F₂, hk₂⟩
  rw [rb, sl] at acc₂ hk₂
  have low₂ : ∀ x, acc36W9 n x → x < segBase n arenaSeg38 := fun x h ↦
    candFrame38_low (Or.inr (Or.inl h))
  refine ⟨F', ext, cacheFamilyOK38_frame_low ok₁ F₂ low₂, un,
    batchPre37_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h),
    acc₂.congr fun s hs ↦ accUpd36_batch hv p off on hs,
    holds_frame F₂ g₁ (by omega) (by unfold acc36W9 acc36Low; omega),
    (F₁.mono fun x h ↦ Or.inl h).trans (F₂.mono fun x h ↦ Or.inr (Or.inl h)), ?_⟩
  omega

end BeyondImp038DenseCallSpec

#print axioms BeyondImp038DenseCallSpec.scratch38_in_frame
#print axioms BeyondImp038DenseCallSpec.caller38_off_frame
#print axioms BeyondImp038DenseCallSpec.candFrame38_low
#print axioms BeyondImp038DenseCallSpec.CacheFamilyOK38.idx
#print axioms BeyondImp038DenseCallSpec.nsPhys38_frame
#print axioms BeyondImp038DenseCallSpec.cacheFamilyOK38_frame_low
#print axioms BeyondImp038DenseCallSpec.cacheFamilyOK38_update
#print axioms BeyondImp038DenseCallSpec.hB38_sub_groupSites
#print axioms BeyondImp038DenseCallSpec.q5_owner_unique38
#print axioms BeyondImp038DenseCallSpec.nsGhostOK38_init
#print axioms BeyondImp038DenseCallSpec.nsGhostOK38_step
#print axioms BeyondImp038DenseCallSpec.denseCallPre38_ns
#print axioms BeyondImp038DenseCallSpec.potCoef38_covers
#print axioms BeyondImp038DenseCallSpec.denseCand38_spec
