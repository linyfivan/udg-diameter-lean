module

public import BeyondImp038DenseMidAudit
public import BeyondImp038FullSaveAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038DenseCand

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep

section Progs

@[expose] public def dCandOf38 (core : Stmt) : Stmt :=
  .seq (scan36 (setTD 181) tstD) (iteCell 52 skipStmt (.seq core acc36Append))

@[expose] public def bodyOf38 (cand : Stmt) : Stmt :=
  .seq flag36 (.seq (iteCell 69 cand skipStmt)
    (.seq (addConstCell 181 181 1) (subConstCell 183 183 1)))

@[expose] public def hLoopOf38 (body : Stmt) : Stmt :=
  .seq save38 (.seq svCtl36 (.seq acc36Init (.seq sCand37 (.seq ldG36
    (.seq (whileCell 183 body) (.seq acc36Export rsCtl36))))))

@[expose] public def dCand38 : Stmt := dCandOf38 denseUnion38C

@[expose] public def body38 : Stmt := bodyOf38 dCand38

@[expose] public def hLoop38U : Stmt := hLoopOf38 body38

public theorem denseCandProgs_eq :
    (∀ (bfs : Stmt) (sp : SymPar33), dCand37 bfs sp = dCandOf38 (.seq smp36 (.seq ordCells36
      (.seq (ord36Call bfs sp slot33StageSrc 189 190) (.seq (scan36 (setTD 181) tstD) bt37Calls)))))
    ∧ (∀ (bfs : Stmt) (sp : SymPar33), body37 bfs sp = bodyOf38 (dCand37 bfs sp)) ∧
    (∀ (bfs : Stmt) {σ : ℕ} (t : Fin σ),
      hLoop38 bfs t = hLoopOf38 (body37 bfs (symPar33 (.auxiliary t)))) ∧
    dCand38 = dCandOf38 denseUnion38C ∧ body38 = bodyOf38 dCand38 ∧ hLoop38U = hLoopOf38 body38 :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl, rfl, rfl⟩

public theorem dCand38_realFree : dCand38.RealFree = true := rfl
public theorem body38_realFree : body38.RealFree = true := rfl
public theorem hLoop38U_realFree : hLoop38U.RealFree = true := rfl

end Progs

section Frame

variable {n : ℕ}

@[expose] public def arenaW38 (n a : ℕ) : Prop :=
  segBase n arenaSeg38 ≤ a ∧ a < segBase n (wsSeg38 + 1)

public theorem port38_low {a : ℕ} (h : type36PortWrites n a) : a < segBase n arenaSeg38 := by
  have hr : round31Writes n a := type36PortWrites_round31 n a h
  by_contra hc
  exact (arena38_not_037 (n := n) (by omega)).2.1 hr

public theorem misc38_low {a : ℕ} (h : misc36W n a) : a < segBase n arenaSeg38 := by
  have := misc36_num n a h
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  omega

public theorem loop38_low {a : ℕ} (h : loop36W n a) : a < segBase n arenaSeg38 := by
  rcases h with h | h | h | h | h
  · have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
    have := (seg38_facts n).2.2.2.2; omega
  · have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
    have := (seg38_facts n).2.2.2.2; omega
  · have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
    have := (seg38_facts n).2.2.2.2; omega
  · exact candFrame38_low (Or.inl h)
  · exact candFrame38_low (Or.inr h)

public theorem duW38_split {t g a : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (h : denseUnionWrites38 n t g a) : batch36Writes n a ∨ arenaW38 n a := by
  obtain ⟨e37, e38, e39, -, -⟩ := seg38_facts n
  rcases h with h | h | h | h
  · exact Or.inl h
  · obtain ⟨lo, hi, -⟩ := inNs38_arena hn ht hg h
    exact Or.inr ⟨by omega, by omega⟩
  · unfold InHeader38 at h
    have : stride38 n ≤ seg n := by
      obtain ⟨-, -, -, hs, -⟩ := zz38_facts hn
      rw [hs]; unfold stride38; exact Nat.pow_le_pow_right (by have := (zz38_facts hn).1; omega)
        (by norm_num)
    exact Or.inr ⟨h.1, by omega⟩
  · unfold InWs38 wsBase38 at h
    exact Or.inr ⟨by omega, h.2⟩

end Frame

section Caller

variable {n : ℕ}

public theorem own38_of_nonempty {ctx : Section74Context n} {L : StaticData74 n}
    (hv : L.Valid ctx.point ctx.Δ) {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {g : Fin L.G} (hne : (hB38 ctx L j t p g).Nonempty) : g ∈ q5PieceGroups L p := by
  have := owned_of_nonempty hv (j : ℕ) ((t : ℕ) + 1) p hne
  simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
  exact this

public theorem calls38_of_round {ctx : Section74Context n} {j : Fin ctx.rounds} {a : ℕ}
    (h : a ≤ (j : ℕ) + 1) (hΔ : ctx.Δ ^ 2 ≤ n) (hn : 32 ≤ n) : a ≤ 5 * zz38 n := by
  have hj := j.isLt
  have er : ctx.rounds = 5 * ctx.Δ + 1 := rfl
  have h1 : ctx.Δ ≤ ctx.Δ ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 := (zz38_facts hn).2.2.1
  omega

public theorem denseCallPre38_at_call
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m m₁ : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (src : DenseSources38 ctx L u j t p crow rowB)
    (cache : CacheFamilyOK38 ctx L F m) (calls : (F t g).a ≤ 5 * zz38 n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (c181 : Holds m 181 g) (hg : DenseGrp L ctx.Δ g)
    (so : ScanOut36 L p (hB38 ctx L j t p g) m₁) (F₁ : FrameOn (scan36Writes n) m m₁)
    (hne : (hB38 ctx L j t p g).Nonempty) :
    DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m₁ where
  pre := pre.local hbfs F₁ (scan36Writes_local n)
  src := src
  hp := hp
  ht := ht
  hΔ := hΔ
  c181 := holds_frame F₁ c181 (by have := word_big n; omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w)
    have := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
    omega
  hg := hg
  own := own38_of_nonempty pre.cur.keep.static.valid hne
  hne := hne
  scan := so
  cache := cacheFamilyOK38_frame_low cache F₁ fun a h ↦
    candFrame38_low (Or.inl (Or.inl (scan36Writes_local n a h)))
  calls := calls

end Caller

section Cand

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem cand38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (src : DenseSources38 ctx L u j t p crow rowB)
    (cache : CacheFamilyOK38 ctx L F m) (calls : (F t g).a ≤ 5 * zz38 n)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (c181 : Holds m 181 g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec dCand38 m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyOK38 ctx L F' m' ∧ OtherNamespacesUnchanged38 F F' t g ∧
      (F' = F ∨ ((hB38 ctx L j t p g).Nonempty ∧ g ∈ q5PieceGroups L p ∧
        CacheFamilyExt38 F F' t g)) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hB38 ctx L j t p g) (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 g ∧ FrameOn (fun a ↦ denseUnionWrites38 n t g a ∨ acc36W n a) m m' ∧
      k + potCoef38 62640 1 n * nsPot38 L p g (F t g).st ≤
        (if (hB38 ctx L j t p g).Nonempty then
          144 * (L.piece p).card + 196 + denseBase38 1008190 ctx L u j t p g +
            (50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
              104 * (L.piece p).card + 80)
        else 144 * (L.piece p).card + 198) +
        potCoef38 62640 1 n * nsPot38 L p g (F' t g).st := by
  have st := pre.cur.keep.static
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hcur : cur ≤ acc36Base n + seg n := by omega
  unfold dCand38 dCandOf38
  refine MemSpec.bind (scanD36_spec st pre.cur.keep.dir pre.c178 pre.words (j := (j : ℕ))
    (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181 (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by
    have := local36_num n x (scan36Writes_local n x h); omega
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦
    candFrame38_low (Or.inl (Or.inl (scan36Writes_local n a h)))
  have F₁' : FrameOn (fun a ↦ denseUnionWrites38 n t g a ∨ acc36W n a) m m₁ :=
    F₁.mono fun a h ↦ Or.inl (Or.inl (Or.inl (scan36Writes_local n a h)))
  have c52 := so.2.2
  unfold Holds at c52
  by_cases hne : (hB38 ctx L j t p g).Nonempty
  · have hc : 0 < (hB38 ctx L j t p g).card := Finset.card_pos.2 hne
    have hcn : (hB38 ctx L j t p g).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    refine MemSpec.iteCell_nonzero c52 (ofNat_word_ne_zero hc (lt_of_le_of_lt hcn (by omega))) ?_
    have dp := denseCallPre38_at_call hbfs pre src cache calls hp ht hΔ c181 hg so F₁ hne
    refine MemSpec.mono (denseCand38_spec denseUnion38C_spec hbfs dp acc₁ cap) ?_
    rintro k₂ m₂ ⟨F', ext, ok, un, pre₂, acc₂, g₂, F₂, hk₂⟩
    refine ⟨F', ok, un, Or.inr ⟨hne, dp.own, ext⟩, pre₂, acc₂, g₂, F₁'.trans F₂, ?_⟩
    simp only [hne, ↓reduceIte]
    omega
  · have he : hB38 ctx L j t p g = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : (hB38 ctx L j t p g).card = 0 := by rw [he]; rfl
    rw [h0] at c52
    refine MemSpec.iteCell_zero c52 ?_
    refine MemSpec.mono (skipStmt_spec m₁) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨F, cache₁, fun _ _ _ ↦ rfl, Or.inl rfl, pre₁, ?_, g₁, F₁', ?_⟩
    · rw [he, Finset.union_empty, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      exact acc₁
    · simp only [hne, ↓reduceIte]; omega

end Cand

section Inv

variable {n : ℕ}

@[expose] public def Touch38 (F₀ F : CacheFamily38) (t lo hi : ℕ) : Prop :=
  ∀ t' g', F t' g' = F₀ t' g' ∨ (t' = t ∧ lo ≤ g' ∧ g' < hi ∧ (F t' g').a = (F₀ t' g').a + 1)

public theorem Touch38.refl (F : CacheFamily38) (t lo hi : ℕ) : Touch38 F F t lo hi :=
  fun _ _ ↦ Or.inl rfl

public theorem Touch38.trans {F₀ F F' : CacheFamily38} {t lo mid hi : ℕ}
    (h₁ : Touch38 F₀ F t lo mid) (h₂ : Touch38 F F' t mid hi) (hl : lo ≤ mid) (hh : mid ≤ hi) :
    Touch38 F₀ F' t lo hi := by
  intro t' g'
  rcases h₂ t' g' with e | ⟨et, l2, u2, a2⟩
  · rw [e]
    rcases h₁ t' g' with e1 | ⟨et1, l1, u1, a1⟩
    · exact Or.inl e1
    · exact Or.inr ⟨et1, l1, by omega, a1⟩
  · rcases h₁ t' g' with e1 | ⟨-, -, u1, -⟩
    · exact Or.inr ⟨et, by omega, u2, by rw [a2, e1]⟩
    · omega

public theorem Touch38.above {F₀ F : CacheFamily38} {t lo hi : ℕ} (h : Touch38 F₀ F t lo hi)
    {g : ℕ} (hg : hi ≤ g) : F t g = F₀ t g := by
  rcases h t g with e | ⟨-, -, u, -⟩
  · exact e
  · omega

@[expose] public def pot38 (L : StaticData74 n) (p : Fin L.count) (t : ℕ) (F : CacheFamily38) :
    ℕ :=
  ∑ g ∈ q5PieceGroups L p, potCoef38 62640 1 n * nsPot38 L p g (F t g).st

public theorem pot38_local {L : StaticData74 n} {p : Fin L.count} {t : ℕ} {g : Fin L.G}
    {F F' : CacheFamily38} (hg : g ∈ q5PieceGroups L p)
    (un : ∀ g' : Fin L.G, g' ≠ g → F' t g' = F t g') :
    pot38 L p t F + potCoef38 62640 1 n * nsPot38 L p g (F' t g).st =
      pot38 L p t F' + potCoef38 62640 1 n * nsPot38 L p g (F t g).st := by
  unfold pot38
  rw [← Finset.add_sum_erase _ _ hg, ← Finset.add_sum_erase _ _ hg]
  have : ∑ x ∈ (q5PieceGroups L p).erase g, potCoef38 62640 1 n * nsPot38 L p x (F t x).st =
      ∑ x ∈ (q5PieceGroups L p).erase g, potCoef38 62640 1 n * nsPot38 L p x (F' t x).st :=
    Finset.sum_congr rfl fun x hx ↦ by rw [un x (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

@[expose] public noncomputable def candCost38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (y : ℕ) : ℕ :=
  if h : y < L.G then
    if DenseGrp L ctx.Δ ⟨y, h⟩ then
      if (hB38 ctx L j t p ⟨y, h⟩).Nonempty then
        144 * (L.piece p).card + 196 + denseBase38 1008190 ctx L u j t p ⟨y, h⟩ +
          (50 * ∑ v ∈ hB38 ctx L j t p ⟨y, h⟩, (cumRows36 ctx L u j t p v).length +
            104 * (L.piece p).card + 80)
      else 144 * (L.piece p).card + 198
    else 0
  else 0

public theorem sv38_off {q : ℕ} (hq : q < 3) :
    ¬ (loop36W n (sv36 n + q) ∨ arenaW38 n (sv36 n + q)) := by
  rintro (w | w)
  · exact sv36_loop_off n _ w ⟨by omega, by omega⟩
  · have := (sv36_eq n).1
    have := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
    have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
    have := w.1
    omega

end Inv

section Body

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem body38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {F : CacheFamily38} {m : Mem (wordWidth 96 n)} {x i : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (src : DenseSources38 ctx L u j t p crow rowB)
    (cache : CacheFamilyOK38 ctx L F m)
    (calls : (F t (L.pieceGrpStart p + x)).a ≤ 5 * zz38 n)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p x) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p + x)) (c183 : Holds m 183 (i + 1))
    (hx : x < L.pieceGrpCount p)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec body38 m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyOK38 ctx L F' m' ∧
      Touch38 F F' t (L.pieceGrpStart p + x) (L.pieceGrpStart p + x + 1) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1))
          (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 (L.pieceGrpStart p + (x + 1)) ∧ Holds m' 183 i ∧
      FrameOn (fun a ↦ loop36W n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F ≤ 96 + candCost38 ctx L u j t p (L.pieceGrpStart p + x) +
        pot38 L p t F' := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hGle := hv.pieceGrp_le p
  have hG : L.pieceGrpStart p + x < L.G := by omega
  have Gn := st.sizes.2.2
  obtain ⟨g, hgdef⟩ : ∃ g : Fin L.G, g = ⟨L.pieceGrpStart p + x, hG⟩ := ⟨_, rfl⟩
  have hgv : (g : ℕ) = L.pieceGrpStart p + x := by rw [hgdef]
  have hsucc := done36_succ ctx L j ((t : ℕ) + 1) p x hG
  have hdisj := done36_disj ctx L j ((t : ℕ) + 1) p x hG
  rw [← hgdef] at hsucc hdisj
  have hDH := done36_sub ctx L j ((t : ℕ) + 1) p x
  have hIH := hBatch_sub_H ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
  have hHP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have capU : acc36Start n (L.piece p).card + 3 * (∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
      (cumRows36 ctx L u j t p v).length +
      ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length) ≤
      acc36Base n + seg n := by
    have := cap36 (u := u) (j := j) (t := t) (S := done36 ctx L j ((t : ℕ) + 1) p x ∪
      hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
      (Finset.union_subset (hDH.trans hHP) (hIH.trans hHP))
    rwa [sum_union36 hdisj] at this
  have capD : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := cap36 (hDH.trans hHP)
  have c181' : Holds m 181 g := by rw [hgv]; exact c181
  have calls' : (F t g).a ≤ 5 * zz38 n := by rw [hgv]; exact calls
  obtain ⟨htt, hgg⟩ := cache.idx t g
  unfold body38 bodyOf38
  refine MemSpec.bind (flag36_spec st hΔ c181') ?_
  rintro k₁ m₁ ⟨fl, F₁, hk₁⟩
  have W₁ : ∀ a, 40 ≤ a ∧ a < 70 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega, by omega,
    by omega⟩
  have pre₁ := batchPre37_misc hbfs pre F₁ W₁
  have acc₁ := acc36_misc acc F₁ rfl capD W₁
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181' (by omega) (by omega)
  have i₁ : Holds m₁ 183 (i + 1) := holds_frame F₁ c183 (by omega) (by omega)
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ misc38_low (W₁ a h)
  have mid : MemSpec (iteCell 69 dCand38 skipStmt) m₁ fun k m' ↦ ∃ F' : CacheFamily38,
        CacheFamilyOK38 ctx L F' m' ∧
        Touch38 F F' t (L.pieceGrpStart p + x) (L.pieceGrpStart p + x + 1) ∧
        BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
        AccAt36 m' (acc36Base n) (L.piece p).card
          (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1))
            (cumRows36 ctx L u j t p)))
          (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
            (cumRows36 ctx L u j t p v).length) ∧
        Holds m' 181 g ∧ Holds m' 183 (i + 1) ∧
        FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a ∨ arenaW38 n a) m₁ m' ∧
        k + pot38 L p t F ≤ 4 + candCost38 ctx L u j t p (L.pieceGrpStart p + x) +
          pot38 L p t F' := by
    unfold Holds at fl
    rw [hsucc, sum_union36 hdisj]
    by_cases hdg : DenseGrp L ctx.Δ g
    · have hle : ¬ L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      refine MemSpec.iteCell_zero fl ?_
      refine MemSpec.mono (cand38_spec hbfs pre₁ src cache₁ calls' acc₁ (by omega) hp ht g₁ hdg
        hΔ) ?_
      rintro k m' ⟨F', ok, un, alt, pre', acc', g', Fr, hk⟩
      have i' : Holds m' 183 (i + 1) := holds_frame Fr i₁ (by omega) fun w ↦ by
        rcases w with w | w
        · exact caller38_off_frame (Or.inl ⟨by omega, by omega⟩) w
        · exact (ctl36_off n 183 (by omega) (by omega)).2 w
      refine ⟨F', ok, ?_, pre', ?_, g', i', ?_, ?_⟩
      · intro t' g''
        by_cases e : (t', g'') = ((t : ℕ), (g : ℕ))
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          rcases alt with rfl | ⟨-, -, ext⟩
          · exact Or.inl rfl
          · subst e1 e2
            obtain ⟨-, -, -, ea⟩ := ext
            exact Or.inr ⟨rfl, by omega, by omega, ea⟩
        · exact Or.inl (un t' g'' e)
      · rw [Nat.mul_add, ← Nat.add_assoc]; exact acc'
      · exact Fr.mono fun a h ↦ by
          rcases h with h | h
          · rcases duW38_split cache.n32 htt hgg h with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
      · have cc : candCost38 ctx L u j t p (L.pieceGrpStart p + x) =
            (if (hB38 ctx L j t p g).Nonempty then
              144 * (L.piece p).card + 196 + denseBase38 1008190 ctx L u j t p g +
                (50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
                  104 * (L.piece p).card + 80)
            else 144 * (L.piece p).card + 198) := by
          unfold candCost38
          simp only [hG, ↓reduceDIte]
          rw [← hgdef]
          simp only [hdg, ↓reduceIte]
        rw [cc]
        rcases alt with rfl | ⟨-, own, -⟩
        · omega
        · have pl := pot38_local (t := (t : ℕ)) (F := F) (F' := F') own fun g' hne ↦
            un _ _ fun e ↦ hne (Fin.ext (Prod.mk.inj e).2)
          omega
    · have hle : L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      have he := hBatch_some_empty ctx L (j : ℕ) ((t : ℕ) + 1) p hdg
      refine MemSpec.iteCell_nonzero fl (ofNat_word_ne_zero (by omega) (by omega)) ?_
      refine MemSpec.mono (skipStmt_spec m₁) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨F, cache₁, Touch38.refl _ _ _ _, pre₁, ?_, g₁, i₁, FrameOn.refl _ _, ?_⟩
      · rw [he, Finset.union_empty, Finset.sum_empty, Nat.add_zero]; exact acc₁
      · have cc : candCost38 ctx L u j t p (L.pieceGrpStart p + x) = 0 := by
          unfold candCost38
          simp only [hG, ↓reduceDIte]
          rw [← hgdef]
          simp only [hdg, ↓reduceIte]
        rw [cc]
  refine MemSpec.bind mid ?_
  rintro k₂ m₂ ⟨F', cache₂, touch, pre₂, acc₂, g₂, i₂, F₂, hk₂⟩
  have capD' : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := by
    rw [hsucc, sum_union36 hdisj]; omega
  have g₂' : Holds m₂ 181 (L.pieceGrpStart p + x) := by rw [← hgv]; exact g₂
  refine MemSpec.bind (addConstCell_spec (dst := 181) (k := 1) (a := L.pieceGrpStart p + x)
    g₂' (by omega) (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨rfl, rfl⟩
  have F₃ : FrameOn (fun a ↦ a = 181) m₂ (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) := by vr_frame
  have i₃ : Holds (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183 (i + 1) :=
    holds_frame F₃ i₂ (by omega) (by omega)
  unfold Holds at i₃
  refine MemSpec.mono (subConstCell_spec (dst := 183) (k := 1) (a := i + 1) i₃ (by omega)
    (by omega) (by omega) (by omega)) ?_
  rintro k₄ m₄ ⟨rfl, rfl⟩
  have F₄ : FrameOn (fun a ↦ a = 181 ∨ a = 183) m₂ (cellUpdate (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 - 1)))) := by vr_frame
  have W₄ : ∀ a, a = 181 ∨ a = 183 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega,
    by omega, by omega⟩
  refine ⟨F', cacheFamilyOK38_frame_low cache₂ F₄ fun a h ↦ misc38_low (W₄ a h), touch,
    batchPre37_misc hbfs pre₂ F₄ W₄, acc36_misc acc₂ F₄ rfl capD' W₄, by vr_val, by vr_val,
    ((F₁.mono fun a h ↦ Or.inl (Or.inl h)).trans (F₂.mono fun a h ↦ ?_)).trans
      (F₄.mono fun a h ↦ Or.inl (by omega)), by omega⟩
  rcases h with h | h | h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr h

set_option maxHeartbeats 1000000 in

public theorem loop38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} {x₁ x₂ x₃ : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (src : DenseSources38 ctx L u j t p crow rowB)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p 0) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p 0,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p)) (c183 : Holds m 183 (L.pieceGrpCount p))
    (s₁ : Holds m (sv36 n) x₁) (s₂ : Holds m (sv36 n + 1) x₂) (s₃ : Holds m (sv36 n + 2) x₃)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec (whileCell 183 body38) m fun k m' ↦ ∃ F : CacheFamily38,
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
      FrameOn (fun a ↦ loop36W n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ ∑ y ∈ Finset.range (L.pieceGrpCount p),
          (100 + candCost38 ctx L u j t p (L.pieceGrpStart p + y)) + 3 + pot38 L p t F := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have hGle := hv.pieceGrp_le p
  have Gn := st.sizes.2.2
  have eS := (sv36_eq n).1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  let Inv : ℕ → Mem (wordWidth 96 n) → ℕ → Prop := fun i m' a ↦ ∃ F : CacheFamily38,
    i ≤ L.pieceGrpCount p ∧ CacheFamilyOK38 ctx L F m' ∧
    Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + (L.pieceGrpCount p - i)) ∧
    BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
    AccAt36 m' (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (L.pieceGrpCount p - i))
        (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p
        (L.pieceGrpCount p - i), (cumRows36 ctx L u j t p v).length) ∧
    Holds m' 181 (L.pieceGrpStart p + (L.pieceGrpCount p - i)) ∧ Holds m' 183 i ∧
    Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
    FrameOn (fun a ↦ loop36W n a ∨ arenaW38 n a) m m' ∧
    a + pot38 L p t F₀ ≤ ∑ y ∈ Finset.range (L.pieceGrpCount p - i),
      (100 + candCost38 ctx L u j t p (L.pieceGrpStart p + y)) + pot38 L p t F
  have start : Inv (L.pieceGrpCount p) m 0 := by
    refine ⟨F₀, le_rfl, cache, ?_, pre, ?_, ?_, c183, s₁, s₂, s₃, FrameOn.refl _ _, ?_⟩
    · exact Touch38.refl _ _ _ _
    · rw [Nat.sub_self]; exact acc
    · rw [Nat.sub_self, Nat.add_zero]; exact c181
    · rw [Nat.sub_self]; simp
  refine MemSpec.mono (MemSpec.whileCell_acc (slot := 183) Inv (by omega)
    (fun i m' a h ↦ by
      obtain ⟨F, hi, -, -, -, -, -, h183, -⟩ := h
      exact ⟨by omega, h183⟩) ?_ start) ?_
  · rintro i m₁ a ⟨F, hi, cache₁, touch₁, pre₁, acc₁, c181₁, c183₁, s₁₁, s₂₁, s₃₁, F₁, ha⟩
    have ex : L.pieceGrpCount p - i = L.pieceGrpCount p - (i + 1) + 1 := by omega
    have calls₁ : (F t (L.pieceGrpStart p + (L.pieceGrpCount p - (i + 1)))).a ≤ 5 * zz38 n := by
      rw [touch₁.above le_rfl]; exact calls _
    refine MemSpec.mono (body38_spec hbfs pre₁ src cache₁ calls₁ acc₁ c181₁ c183₁ (by omega) hp ht
      hΔ) ?_
    rintro k m₂ ⟨F', cache₂, touch₂, pre₂, acc₂, c181₂, c183₂, F₂, hk⟩
    have off : ∀ q, q < 3 → ¬ (loop36W n (sv36 n + q) ∨ arenaW38 n (sv36 n + q)) :=
      fun q hq ↦ sv38_off hq
    have off0 : ¬ (loop36W n (sv36 n) ∨ arenaW38 n (sv36 n)) := by simpa using off 0 (by omega)
    refine ⟨F', by omega, cache₂, ?_, pre₂, ?_, ?_, c183₂, holds_frame F₂ s₁₁ (by omega) off0,
      holds_frame F₂ s₂₁ (by omega) (off 1 (by omega)),
      holds_frame F₂ s₃₁ (by omega) (off 2 (by omega)), F₁.trans F₂, ?_⟩
    · rw [ex, ← Nat.add_assoc]; exact touch₁.trans touch₂ (by omega) (by omega)
    · rw [ex]; exact acc₂
    · rw [ex]; exact c181₂
    · rw [ex, Finset.sum_range_succ]
      omega
  · rintro k m' ⟨a', ⟨F, -, ok, touch, pre', acc', -, -, s₁', s₂', s₃', F', ha'⟩, hk⟩
    rw [Nat.sub_zero, done36_all hv] at acc'
    rw [Nat.sub_zero] at ha' touch
    exact ⟨F, ok, touch, pre', acc', s₁', s₂', s₃', F', by omega⟩

end Body

section Main

variable {n : ℕ}

@[expose] public noncomputable def hLoop38UCost (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crowP : Fin n → List (ℕ × ℕ)) : ℕ :=
  save38Cost L p crowP +
    50 + (30 * (L.piece p).card + 78) + spCost37 ctx L Ps padS padD u j t p + 120 +
    (∑ y ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost38 ctx L u j t p (L.pieceGrpStart p + y)) + 3) +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75) + 70

set_option maxHeartbeats 1000000 in

public theorem hLoop38U_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m)
    (src : DenseSources38 ctx L u j t p crowP rowB)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec hLoop38U m fun k m' ↦ ∃ F : CacheFamily38,
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p
        (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      BatchPre37 Ready ctx L padS u j t p crowP rowB m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Holds m' 181 x₂ ∧ Holds m' 183 x₃ ∧
      Holds m' ctl31Leg (lay33Route n) ∧
      FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ hLoop38UCost ctx L Ps padS padD u j t p crowP + pot38 L p t F := by
  have st₀ := pre.cur.keep.static
  have hv := st₀.valid
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have big := LF.2.2.2.2.2.2.2.2.2.2
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, eB, quad, low, fit, eS'⟩ := acc36_lay n
  have hHP : routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆ L.piece p := routeSet33_sub ctx L j _ p _
  have svOff : ∀ (W : ℕ → Prop), (∀ a, W a → batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨
      a < 256) → ∀ q, q < 3 → ¬ W (sv36 n + q) := fun W hW q hq w ↦
    sv36_off n _ (hW _ w) ⟨by omega, by omega⟩
  have lowP : ∀ a, type36PortWrites n a → a < segBase n arenaSeg38 := fun a h ↦ port38_low h
  unfold hLoop38U hLoopOf38

  refine MemSpec.bind (save38_spec hbfs pre) ?_
  rintro k₁ m₁ ⟨pre₁, -, -, F₁', hk₁⟩
  have F₁ : FrameOn (ty31CW n 1) m m₁ := F₁'.mono (save38W_ty31CW n)
  have G₁ : FrameOn (type36PortWrites n) m m₁ := F₁.mono fun a h ↦ Or.inl h
  have cache₁ := cacheFamilyOK38_frame_low cache G₁ lowP
  have g175 : Holds m₁ 175 (pieceGround74 ctx L p).card :=
    holds_frame F₁' c175 (by omega) fun w ↦ by have := save38W_low n _ w; omega
  have W₁ : ∀ a, ty31CW n 1 a → type31Writes n a := fun a h ↦ ty31CW_type n 1 a h
  have c181₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c181
  have c183₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (svCtl36_spec pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) ?_
  rintro k₂ m₂ ⟨s₁, s₂, s₃, F₂, hk₂⟩
  have pre₂ := batchPre37_misc hbfs pre₁ F₂ fun a h ↦ by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr h)
  have G₂ : FrameOn (type36PortWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have cache₂ := cacheFamilyOK38_frame_low cache₁ G₂ lowP

  refine MemSpec.bind (acc36Init_spec pre₂.cur.keep.static p pre₂.c178) ?_
  rintro k₃ m₃ ⟨acc₃, -, -, F₃, hk₃⟩
  have pre₃ := batchPre37_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
  have G₃ : FrameOn (type36PortWrites n) m₂ m₃ := F₃.mono fun a h ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  have cache₃ := cacheFamilyOK38_frame_low cache₂ G₃ lowP
  have o₃ := svOff (acc36W9 n) fun a h ↦ Or.inr (Or.inl (Or.inl h))
  have s₁₃ := holds_frame F₃ s₁ (by omega) (by simpa using o₃ 0 (by omega))
  have s₂₃ := holds_frame F₃ s₂ (by omega) (o₃ 1 (by omega))
  have s₃₃ := holds_frame F₃ s₃ (by omega) (o₃ 2 (by omega))
  have acc₃' : AccAt36 m₃ (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 ∅ (cumRows36 ctx L u j t p))) (acc36Start n (L.piece p).card) := by
    rw [posRow36_restr_empty]; exact acc₃

  refine MemSpec.bind (sCand37_spec (Ps := Ps) (padD := padD) hbfs pre₃ acc₃'
    (cap36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)) hp ht hΔ) ?_
  rintro k₄ m₄ ⟨pre₄, acc₄, F₄, recS, hk₄⟩
  rw [Finset.empty_union, ← done36_zero hv (j : ℕ) ((t : ℕ) + 1) p] at acc₄
  have G₄ : FrameOn (type36PortWrites n) m₃ m₄ := F₄.mono fun a h ↦ by
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
  have cache₄ := cacheFamilyOK38_frame_low cache₃ G₄ lowP
  have o₄ := svOff (fun a ↦ batch36Writes n a ∨ acc36W n a) fun a h ↦ by tauto
  have s₁₄ := holds_frame F₄ s₁₃ (by omega) (by simpa using o₄ 0 (by omega))
  have s₂₄ := holds_frame F₄ s₂₃ (by omega) (o₄ 1 (by omega))
  have s₃₄ := holds_frame F₄ s₃₃ (by omega) (o₄ 2 (by omega))

  refine MemSpec.bind (ldG36_spec pre₄.cur.keep.static pre₄.c178) ?_
  rintro k₅ m₅ ⟨g₅, n₅, F₅, hk₅⟩
  have W₅ : ∀ a, ((40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₅ := batchPre37_misc hbfs pre₄ F₅ W₅
  have acc₅ := acc36_misc acc₄ F₅ rfl (cap36 (done36_sub ctx L j _ p 0 |>.trans hHP)) W₅
  have G₅ : FrameOn (type36PortWrites n) m₄ m₅ := F₅.mono fun a h ↦ by
    rcases h with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have cache₅ := cacheFamilyOK38_frame_low cache₄ G₅ lowP
  have s₁₅ := holds_frame F₅ s₁₄ (by omega) (by omega)
  have s₂₅ := holds_frame F₅ s₂₄ (by omega) (by omega)
  have s₃₅ := holds_frame F₅ s₃₄ (by omega) (by omega)

  refine MemSpec.bind (loop38_spec hbfs pre₅ src cache₅ calls acc₅ (by simpa using g₅) n₅ s₁₅ s₂₅
    s₃₅ hp ht hΔ) ?_
  rintro k₆ m₆ ⟨F, cache₆, touch, pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, hk₆⟩
  have G₆ : FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m₅ m₆ := F₆.mono fun a h ↦ by
    rcases h with h | h
    · refine Or.inl ?_
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    · exact Or.inr h

  refine MemSpec.bind (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP)) ?_
  rintro k₇ m₇ ⟨list, -, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have G₇ : FrameOn (type36PortWrites n) m₆ m₇ := F₇.mono fun a h ↦
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
  have cache₇ := cacheFamilyOK38_frame_low cache₆ G₇ lowP
  have o₇ := svOff (acc36W8 n) fun a h ↦ Or.inr (Or.inl (Or.inr h))
  have s₁₇ := holds_frame F₇ s₁₆ (by omega) (by simpa using o₇ 0 (by omega))
  have s₂₇ := holds_frame F₇ s₂₆ (by omega) (o₇ 1 (by omega))
  have s₃₇ := holds_frame F₇ s₃₆ (by omega) (o₇ 2 (by omega))

  refine MemSpec.mono (rsCtl36_spec pre₇.cur.keep.dir pre₇.cur.keep.static.dirs.dir.1 s₁₇ s₂₇
    s₃₇) ?_
  rintro k₈ m₈ ⟨r175, r181, r183, r191, F₈, hk₈⟩
  have W₈ : ∀ a, (a = 66 ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₈ := batchPre37_misc hbfs pre₇ F₈ W₈
  have G₈ : FrameOn (type36PortWrites n) m₇ m₈ := F₈.mono fun a h ↦ by
    rcases h with h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have cache₈ := cacheFamilyOK38_frame_low cache₇ G₈ lowP
  have list₈ : RowList74 m₈ (slotBase74 n 8) (L.pieceRows74 p
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) := by
    rw [pieceRows74_eq_glRows]
    exact RowList74.of_same list (F₈.same fun i li _ ↦ by omega)
  have glT : glTot (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p))) (L.piece p).card =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length := by
    rw [glTot_posRow36 hv, ← Finset.sum_subset hHP fun v _ hv ↦ by simp [restr36, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [restr36, hv]
  rw [glT] at hk₇
  refine ⟨F, cache₈, touch, list₈, recS, pre₈, r175, r181, r183, r191, ?_, ?_⟩
  · have H₁ : FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m m₅ :=
      ((((G₁.trans G₂).trans G₃).trans G₄).trans G₅).mono fun a h ↦ Or.inl h
    have H₂ : FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m₆ m₈ :=
      (G₇.trans G₈).mono fun a h ↦ Or.inl h
    exact (H₁.trans G₆).trans H₂
  · unfold hLoop38UCost
    omega

end Main

section Safe

variable {n : ℕ}

public theorem Touch38.calls_le {F₀ F : CacheFamily38} {t lo hi c : ℕ} (h : Touch38 F₀ F t lo hi)
    (h₀ : ∀ t' g', (F₀ t' g').a ≤ c) : ∀ t' g', (F t' g').a ≤ c + 1 := by
  intro t' g'
  rcases h t' g' with e | ⟨-, -, -, e⟩
  · rw [e]; exact (h₀ t' g').trans (Nat.le_succ c)
  · rw [e]; exact Nat.succ_le_succ (h₀ t' g')

public theorem dCand38_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (src : DenseSources38 ctx L u j t p crow rowB)
    (cache : CacheFamilyOK38 ctx L F m) (calls : (F t g).a ≤ 5 * zz38 n)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (c181 : Holds m 181 g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) :
    SafeAtG U dCand38 m :=
  SafeAtG.of_realFree_memSpec dCand38_realFree
    (cand38_spec hbfs pre src cache calls acc cap hp ht c181 hg hΔ)

public theorem hLoop38U_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m)
    (src : DenseSources38 ctx L u j t p crowP rowB)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    SafeAtG U hLoop38U m :=
  SafeAtG.of_realFree_memSpec hLoop38U_realFree
    (hLoop38U_spec (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) hbfs pre src cache calls c175 c181
      c183 hp ht hΔ)

public theorem hRows38 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} :
    ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordC33 ctx u j t)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) v) := by
  intro v hv
  have e : restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) v =
      cumRows36 ctx L u j t p v := by simp [restr36, hv]
  rw [e]
  exact cumRows36_runsOk38 v

end Safe

end BeyondImp038DenseCand

#print axioms BeyondImp038DenseCand.denseCandProgs_eq
#print axioms BeyondImp038DenseCand.dCand38_realFree
#print axioms BeyondImp038DenseCand.body38_realFree
#print axioms BeyondImp038DenseCand.hLoop38U_realFree
#print axioms BeyondImp038DenseCand.port38_low
#print axioms BeyondImp038DenseCand.misc38_low
#print axioms BeyondImp038DenseCand.loop38_low
#print axioms BeyondImp038DenseCand.duW38_split
#print axioms BeyondImp038DenseCand.own38_of_nonempty
#print axioms BeyondImp038DenseCand.calls38_of_round
#print axioms BeyondImp038DenseCand.denseCallPre38_at_call
#print axioms BeyondImp038DenseCand.cand38_spec
#print axioms BeyondImp038DenseCand.Touch38.trans
#print axioms BeyondImp038DenseCand.Touch38.above
#print axioms BeyondImp038DenseCand.pot38_local
#print axioms BeyondImp038DenseCand.sv38_off
#print axioms BeyondImp038DenseCand.body38_spec
#print axioms BeyondImp038DenseCand.loop38_spec
#print axioms BeyondImp038DenseCand.hLoop38U_spec
#print axioms BeyondImp038DenseCand.Touch38.calls_le
#print axioms BeyondImp038DenseCand.dCand38_safe
#print axioms BeyondImp038DenseCand.hLoop38U_safe
#print axioms BeyondImp038DenseCand.hRows38
