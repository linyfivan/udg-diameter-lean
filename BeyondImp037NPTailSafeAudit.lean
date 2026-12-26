module

public import BeyondImp037NPBatchSafeAudit
public import BeyondImp037RoundTypeAudit

set_option autoImplicit false

namespace BeyondImp037NPTailSafe

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp037Param BeyondImp036NPGlueSafe BeyondImp037NPOrdSafe
  BeyondImp037NPBatchSafe BeyondImp037Views BeyondImp037Batch BeyondImp037Loop
  BeyondImp037TwoBatch BeyondImp037Call BeyondImp037CallFam BeyondImp037TypeRest
  BeyondImp037RoundType

section RealFree

public theorem ty33Cls_realFree : ty33Cls.RealFree = true := rfl
public theorem cv37T4_realFree : cv37T4.RealFree = true := rfl
public theorem cv37T5_realFree : cv37T5.RealFree = true := rfl
public theorem ty37Conv2_realFree : ty37Conv2.RealFree = true := rfl
public theorem cv37T3d_realFree : cv37T3d.RealFree = true := rfl
public theorem stitch33_realFree : stitch33.RealFree = true := rfl
public theorem save37_realFree : save37.RealFree = true := rfl

end RealFree

section Loop

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem body37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x i : ℕ}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 (main37Ctx point L) L j ((t : ℕ) + 1) p x)
        (cumRows36 (main37Ctx point L) L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 (main37Ctx point L) L j ((t : ℕ) + 1) p x,
        (cumRows36 (main37Ctx point L) L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p + x)) (c183 : Holds m 183 (i + 1))
    (hx : x < L.pieceGrpCount p)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    SafeAtG (BaselineEntry37 point) (body37 bfs74 (symPar33 (.auxiliary t))) m := by
  have hbfs := bfs74_seeds
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hGle := hv.pieceGrp_le p
  have hG : L.pieceGrpStart p + x < L.G := by omega
  have Gn := st.sizes.2.2
  set g : Fin L.G := ⟨L.pieceGrpStart p + x, hG⟩ with hgdef
  set D := done36 (main37Ctx point L) L j ((t : ℕ) + 1) p x with hD
  have hdisj := done36_disj (main37Ctx point L) L j ((t : ℕ) + 1) p x hG
  have hDH := done36_sub (main37Ctx point L) L j ((t : ℕ) + 1) p x
  have hIH := hBatch_sub_H (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g)
  have hHP := routeSet33_sub (main37Ctx point L) L j ((t : ℕ) + 1) p .h
  have capU : acc36Start n (L.piece p).card + 3 * (∑ v ∈ D,
      (cumRows36 (main37Ctx point L) L u j t p v).length +
      ∑ v ∈ hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g),
        (cumRows36 (main37Ctx point L) L u j t p v).length) ≤ acc36Base n + seg n := by
    have := cap36 (u := u) (j := j) (t := t) (S := D ∪ hBatch (main37Ctx point L) L
      (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g))
      (Finset.union_subset (hDH.trans hHP) (hIH.trans hHP))
    rwa [sum_union36 hdisj] at this
  have capD : acc36Start n (L.piece p).card + 3 * ∑ v ∈ D,
      (cumRows36 (main37Ctx point L) L u j t p v).length ≤ acc36Base n + seg n :=
    cap36 (hDH.trans hHP)
  have c181' : Holds m 181 g := c181
  unfold body37

  refine SafeAtG.bind (flag36_spec st hΔ c181') (flag36_safe st hΔ c181') ?_
  rintro k₁ m₁ ⟨fl, F₁, hk₁⟩
  have W₁ : ∀ a, 40 ≤ a ∧ a < 70 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega, by omega,
    by omega⟩
  have pre₁ := batchPre37_misc hbfs pre F₁ W₁
  have acc₁ := acc36_misc acc F₁ rfl capD W₁
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181' (by omega) (by omega)
  have i₁ : Holds m₁ 183 (i + 1) := holds_frame F₁ c183 (by omega) (by omega)

  have tail : ∀ m₂ : Mem (wordWidth 96 n), Holds m₂ 181 (L.pieceGrpStart p + x) →
      Holds m₂ 183 (i + 1) →
      SafeAtG (BaselineEntry37 point)
        (.seq (addConstCell 181 181 1) (subConstCell 183 183 1)) m₂ := by
    intro m₂ g₂ i₂
    have add := addConstCell_spec (dst := 181) (k := 1) (a := L.pieceGrpStart p + x) g₂
      (by omega) (by omega) (by omega)
    refine SafeAtG.bind add (SafeAtG.of_realFree_memSpec rfl add) ?_
    rintro k₃ m₃ ⟨rfl, rfl⟩
    have F₃ : FrameOn (fun a ↦ a = 181) m₂ (cellUpdate m₂ 181
        (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) :=
      frame_single rfl (by omega)
    have i₃ := holds_frame F₃ i₂ (by omega) (by omega)
    unfold Holds at i₃
    exact SafeAtG.of_realFree_memSpec rfl (subConstCell_spec (dst := 183) (k := 1) (a := i + 1) i₃
      (by omega) (by omega) (by omega) (by omega))
  unfold Holds at fl
  by_cases hdg : DenseGrp L (main37Ctx point L).Δ g
  ·
    have hle : ¬ L.groupSize g * (main37Ctx point L).Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
    simp only [hle, ↓reduceIte] at fl
    have cap : acc36Start n (L.piece p).card + 3 * ∑ v ∈ D,
        (cumRows36 (main37Ctx point L) L u j t p v).length +
        3 * ∑ v ∈ hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g),
          (cumRows36 (main37Ctx point L) L u j t p v).length ≤ acc36Base n + seg n := by omega
    have cand := cand37_spec (Ps := Ps) (padD := padD) hbfs pre₁ acc₁ cap hp hpP ht g₁
      hdg hΔ hd (hpad g)
    refine SafeAtG.bind (Q := fun _ m' ↦ Holds m' 181 (L.pieceGrpStart p + x) ∧
        Holds m' 183 (i + 1))
      (MemSpec.iteCell_zero fl (MemSpec.mono cand fun k m' ⟨_, _, g', F', _⟩ ↦
        ⟨g', holds_frame F' i₁ (by omega) fun w ↦ by
          have := ctl36_off n 183 (by omega) (by omega); tauto⟩))
      (SafeAtG.iteCell (by omega) fl
        (fun _ ↦ dCand37_safe pre₁ acc₁ cap hp hpP ht g₁ hdg hΔ hd (hpad g))
        fun h ↦ absurd rfl h) ?_
    rintro k₂ m₂ ⟨g₂, i₂⟩
    exact tail m₂ g₂ i₂
  ·
    have hle : L.groupSize g * (main37Ctx point L).Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
    simp only [hle, ↓reduceIte] at fl
    have nz : BitVec.ofNat (wordWidth 96 n) 1 ≠ 0 := ofNat_word_ne_zero (by omega) (by omega)
    refine SafeAtG.bind (Q := fun _ m' ↦ Holds m' 181 (L.pieceGrpStart p + x) ∧
        Holds m' 183 (i + 1))
      (MemSpec.iteCell_nonzero fl nz (MemSpec.mono (skipStmt_spec m₁) fun k m' ⟨_, e⟩ ↦
        e ▸ ⟨g₁, i₁⟩))
      (SafeAtG.iteCell (by omega) fl (fun h ↦ absurd h nz)
        fun _ ↦ SafeAtG.of_realFree_memSpec skipStmt_realFree (skipStmt_spec m₁)) ?_
    rintro k₂ m₂ ⟨g₂, i₂⟩
    exact tail m₂ g₂ i₂

set_option maxHeartbeats 400000 in

public theorem loop37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 (main37Ctx point L) L j ((t : ℕ) + 1) p 0)
        (cumRows36 (main37Ctx point L) L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 (main37Ctx point L) L j ((t : ℕ) + 1) p 0,
        (cumRows36 (main37Ctx point L) L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p)) (c183 : Holds m 183 (L.pieceGrpCount p))
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    SafeAtG (BaselineEntry37 point)
      (whileCell 183 (body37 bfs74 (symPar33 (.auxiliary t)))) m := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have hGle := hv.pieceGrp_le p
  have Gn := st.sizes.2.2
  set cnt := L.pieceGrpCount p with hcnt
  set sg := L.pieceGrpStart p with hsg
  let Inv : Mem (wordWidth 96 n) → Prop := fun m' ↦ ∃ i, i ≤ cnt ∧
    BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t p crow
      rowB m' ∧
    AccAt36 m' (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 (main37Ctx point L) L j ((t : ℕ) + 1) p (cnt - i))
        (cumRows36 (main37Ctx point L) L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 (main37Ctx point L) L j ((t : ℕ) + 1) p
        (cnt - i), (cumRows36 (main37Ctx point L) L u j t p v).length) ∧
    Holds m' 181 (sg + (cnt - i)) ∧ Holds m' 183 i

  have pred : ∀ (m' : Mem (wordWidth 96 n)) (i : ℕ) (v : BitVec (wordWidth 96 n)),
      Holds m' 183 i → m' (BitVec.ofNat (wordWidth 96 n) 183) = some (.word v) → v ≠ 0 →
      ∃ i', i = i' + 1 := by
    intro m' i v h183 cell nz
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [h183] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · exact ⟨i - 1, by omega⟩
  refine SafeAtG.whileCell (Inv := Inv) (by omega) (fun m' ⟨i, _, _, _, _, h183⟩ ↦ ⟨_, h183⟩)
    ?_ ?_ ⟨cnt, le_rfl, pre, by rw [Nat.sub_self]; exact acc,
      by rw [Nat.sub_self, Nat.add_zero]; exact c181, c183⟩
  · rintro m' v ⟨i, hi, pre₁, acc₁, c181₁, c183₁⟩ cell nz
    obtain ⟨i, rfl⟩ := pred m' _ v c183₁ cell nz
    have ex : cnt - i = cnt - (i + 1) + 1 := by omega
    refine (PostOn.of_memSpec (body37_spec (Ps := Ps) (padD := padD) bfs74_seeds pre₁
      acc₁ c181₁ c183₁ (by omega) hp hpP ht hΔ hd hpad)).mono ?_
    rintro m₂ ⟨k, pre₂, acc₂, c181₂, c183₂, -⟩
    exact ⟨i, by omega, pre₂, by rw [ex]; exact acc₂, by rw [ex]; exact c181₂, c183₂⟩
  · rintro m' v ⟨i, hi, pre₁, acc₁, c181₁, c183₁⟩ cell nz
    obtain ⟨i, rfl⟩ := pred m' _ v c183₁ cell nz
    exact body37_safe pre₁ acc₁ c181₁ c183₁ (by omega) hp hpP ht hΔ hd hpad

end Loop

section HLoop

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem hLoop37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crowP rowB m)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    SafeAtG (BaselineEntry37 point) (hLoop37 bfs74 t) m := by
  have hbfs := bfs74_seeds
  have st₀ := pre.cur.keep.static
  have hv := st₀.valid
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have big := LF.2.2.2.2.2.2.2.2.2.2
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, eB, quad, low, fit, eS'⟩ := acc36_lay n
  have hHP : routeSet33 (main37Ctx point L) L j ((t : ℕ) + 1) p .h ⊆ L.piece p :=
    routeSet33_sub (main37Ctx point L) L j _ p _
  have svOff : ∀ (W : ℕ → Prop), (∀ a, W a → batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨
      a < 256) → ∀ q, q < 3 → ¬ W (sv36 n + q) := fun W hW q hq w ↦
    sv36_off n _ (hW _ w) ⟨by omega, by omega⟩
  unfold hLoop37

  refine SafeAtG.bind (save37_spec hbfs pre hp ht)
    (SafeAtG.of_realFree_memSpec save37_realFree (save37_spec hbfs pre hp ht)) ?_
  rintro k₁ m₁ ⟨crow, cv, eqH, offH, pre₁, -, F₁, hk₁⟩
  have g175 : Holds m₁ 175 (pieceGround74 (main37Ctx point L) L p).card := cv.2.2.2.2.2.1
  have W₁ : ∀ a, ty31CW n 1 a → type31Writes n a := fun a h ↦ ty31CW_type n 1 a h
  have c181₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c181
  have c183₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c183

  refine SafeAtG.bind (svCtl36_spec pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) (svCtl36_safe pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) ?_
  rintro k₂ m₂ ⟨s₁, s₂, s₃, F₂, hk₂⟩
  have pre₂ := batchPre37_misc hbfs pre₁ F₂ fun a h ↦ by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr h)

  refine SafeAtG.bind (acc36Init_spec pre₂.cur.keep.static p pre₂.c178)
    (acc36Init_safe pre₂.cur.keep.static p pre₂.c178) ?_
  rintro k₃ m₃ ⟨acc₃, -, -, F₃, hk₃⟩
  have pre₃ := batchPre37_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
  have o₃ := svOff (acc36W9 n) fun a h ↦ Or.inr (Or.inl (Or.inl h))
  have s₁₃ := holds_frame F₃ s₁ (by omega) (by simpa using o₃ 0 (by omega))
  have s₂₃ := holds_frame F₃ s₂ (by omega) (o₃ 1 (by omega))
  have s₃₃ := holds_frame F₃ s₃ (by omega) (o₃ 2 (by omega))
  have acc₃' : AccAt36 m₃ (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 ∅ (cumRows36 (main37Ctx point L) L u j t p)))
      (acc36Start n (L.piece p).card) := by
    rw [posRow36_restr_empty]; exact acc₃

  have capS := cap36 (u := u) (j := j) (t := t)
    (hBatch_sub_piece (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p none)
  refine SafeAtG.bind (sCand37_spec (Ps := Ps) (padD := padD) hbfs pre₃ acc₃' capS hp ht hΔ)
    (sCand37_safe pre₃ acc₃' capS hp ht hΔ) ?_
  rintro k₄ m₄ ⟨pre₄, acc₄, F₄, recS, hk₄⟩
  rw [Finset.empty_union, ← done36_zero hv (j : ℕ) ((t : ℕ) + 1) p] at acc₄
  have o₄ := svOff (fun a ↦ batch36Writes n a ∨ acc36W n a) fun a h ↦ by tauto
  have s₁₄ := holds_frame F₄ s₁₃ (by omega) (by simpa using o₄ 0 (by omega))
  have s₂₄ := holds_frame F₄ s₂₃ (by omega) (o₄ 1 (by omega))
  have s₃₄ := holds_frame F₄ s₃₃ (by omega) (o₄ 2 (by omega))

  refine SafeAtG.bind (ldG36_spec pre₄.cur.keep.static pre₄.c178)
    (ldG36_safe pre₄.cur.keep.static pre₄.c178) ?_
  rintro k₅ m₅ ⟨g₅, n₅, F₅, hk₅⟩
  have W₅ : ∀ a, ((40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₅ := batchPre37_misc hbfs pre₄ F₅ W₅
  have acc₅ := acc36_misc acc₄ F₅ rfl (cap36 (done36_sub (main37Ctx point L) L j _ p 0 |>.trans hHP))
    W₅
  have s₁₅ := holds_frame F₅ s₁₄ (by omega) (by omega)
  have s₂₅ := holds_frame F₅ s₂₄ (by omega) (by omega)
  have s₃₅ := holds_frame F₅ s₃₄ (by omega) (by omega)

  have g₅' : Holds m₅ 181 (L.pieceGrpStart p) := by simpa using g₅
  refine SafeAtG.bind (loop37_spec (Ps := Ps) (padD := padD) hbfs pre₅ acc₅ g₅' n₅ s₁₅ s₂₅
    s₃₅ hp hpP ht hΔ hd hpad) (loop37_safe pre₅ acc₅ g₅' n₅ hp hpP ht hΔ hd hpad) ?_
  rintro k₆ m₆ ⟨pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, recD, hk₆⟩

  refine SafeAtG.bind (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP))
    (acc36Export_safe pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP)) ?_
  rintro k₇ m₇ ⟨list, -, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have o₇ := svOff (acc36W8 n) fun a h ↦ Or.inr (Or.inl (Or.inr h))
  have s₁₇ := holds_frame F₇ s₁₆ (by omega) (by simpa using o₇ 0 (by omega))
  have s₂₇ := holds_frame F₇ s₂₆ (by omega) (o₇ 1 (by omega))
  have s₃₇ := holds_frame F₇ s₃₆ (by omega) (o₇ 2 (by omega))

  exact rsCtl36_safe pre₇.cur.keep.dir pre₇.cur.keep.static.dirs.dir.1 s₁₇ s₂₇ s₃₇

end HLoop

section Rest

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem ty37Rest_safe {K0 : RoundConsts74} {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 (main37Ctx point L) L u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 (main37Ctx point L) u j (prevType31 t))
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j m)
    (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    SafeAtG (BaselineEntry37 point) (ty37Rest bfs74 t) m := by
  have hbfs := bfs74_seeds
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, bankL, c178, -, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have WC : ∀ a, ty33ClsW n a → type33Writes n a := fun a h ↦ (ty33ClsW_facts n a h).2.1
  have W34 : ∀ a, (ty31CW n 3 a ∨ ty31CW n 4 a) → type33Writes n a := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl (ty31CW_type n 3 a h)
    · exact Or.inl (ty31CW_type n 4 a h)
  unfold ty37Rest

  have cls := ty37Cls_spec K c178 qok l2 l7 cfacts cbd
  refine SafeAtG.bind cls (SafeAtG.of_realFree_memSpec ty33Cls_realFree cls) ?_
  rintro k₁ m₁ ⟨words₁, -, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ WC K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have cur₁ := cur37_type33_frame hbfs cur (F₁.mono WC) K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) c183

  have conv := ty37Conv2_spec ht hp hSb base₁ sS₁ words₁ qok l2₁ l7₁ cfacts cbd
  refine SafeAtG.bind conv (SafeAtG.of_realFree_memSpec ty37Conv2_realFree conv) ?_
  rintro k₂ m₂ ⟨oX, oY, oXo, oYo, lX₂, l2₂, l7₂, base₂, sS₂, words₂, F₂, hk₂⟩
  obtain ⟨K₂, -, c178₂, c182₂, c181₂⟩ := id base₂
  have cur₂ := cur37_type33_frame hbfs cur₁ (F₂.mono W34) K₂.static K₂.posClean
  have jc₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) jc₁
  have c183₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) c183₁
  have cellsX := type74_cells K₂.static oXo.2.1
  have cellsY := type74_cells K₂.static oYo.2.1

  have spre := savePre37_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine SafeAtG.bind (hLoop37_spec (Ps := Ps) (padD := padD) hbfs spre c181₂ c183₂ hp hpP
    ht hΔ hd hpad) (hLoop37_safe spre c181₂ c183₂ hp hpP ht hΔ hd hpad) ?_
  rintro k₃ m₃ ⟨crowS, -, -, list8, recs, preL, r175, r181, r183, r191, F₃, hk₃⟩
  have lX₃ := ty33_slotKeep F₃ lX₂ cellsX fun a h ↦ by have := (port36_num n a h).2; omega
  have lY₃ := ty33_slotKeep F₃ oYo.1 cellsY fun a h ↦ by have := (port36_num n a h).2; omega
  have fH := hRows36 recs
  have fX := oXo.runsOk (routeSet33_sub (main37Ctx point L) L j _ p _)
  have fY := oYo.runsOk (routeSet33_sub (main37Ctx point L) L j _ p _)
  have b1 : segBase n 28 ≤ lay33Route n := by omega
  have b2 : lay33Route n + n ≤ segBase n 29 := by omega

  have sti := stitch33_spec (main37Ctx point L) L j ((t : ℕ) + 1) p preL.cur.keep.static
    (ord := ordC33 (main37Ctx point L) u j t) fX fY fH oXo.2.2.2.1 oYo.2.2.2.1 lX₃ lY₃ list8
    preL.words r175 preL.c178 r191 b1 b2
  exact SafeAtG.of_realFree_memSpec stitch33_realFree sti

public theorem cv37T3d_safe {K0 : RoundConsts74} {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m) :
    SafeAtG (BaselineEntry37 point) cv37T3d m :=
  SafeAtG.of_realFree_memSpec cv37T3d_realFree
    (ty37Tail0_spec (cg := c31Const 450 300) ht hp hSb pre)

end Rest

section Disp

@[expose] public def Ty37TailSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (tail : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : UDG.Spec.Input n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main37Ctx point L)) (j : Fin (main37Ctx point L).rounds)
    (t : Fin (main37Ctx point L).σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow o3 crow : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 (main37Ctx point L) L → p ∈ Ps j →
    (main37Ctx point L).Δ ^ 2 ≤ n → depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n →
    (∀ g, padD j g u = []) →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    Ty37Pre (Kof n) (main37Ctx point L) L u j t p Sb prow o3 q m →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (main37Ctx point L) u j (prevType31 t))
          (pieceGround74 (main37Ctx point L) L p)
          (clipRow74 (main37Ctx point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Cur37 Ready (main37Ctx point L) L padS u j m →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    SafeAtG (BaselineEntry37 point) tail m

public theorem ty37Tail_safe_exact {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {τ : ℕ}
    (hc : Holds m 182 τ) (h1 : 1 ≤ τ) (h2 : τ ≤ 36) (hw : 182 < 2 ^ w)
    (hT1 : τ = 1 → SafeAtG U cv37T3d (cellUpdate m 151 (.word (BitVec.ofNat w 0))))
    (hT2 : 2 ≤ τ → SafeAtG U (ty37RestN bfs (τ - 1))
      (cellUpdate (cellUpdate m 151 (.word (BitVec.ofNat w (τ - 1)))) 150
        (.word (BitVec.ofNat w 0)))) :
    SafeAtG U (ty37Tail bfs) m := by
  unfold ty37Tail
  have sub := subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := τ) hc hw (by omega)
    (by omega) h1
  refine SafeAtG.bind sub (SafeAtG.of_realFree_memSpec (subConstCell_realFree _ _ _) sub) ?_
  rintro k₀ m₁ ⟨-, rfl⟩
  refine SafeAtG.iteCell (by omega) (cellUpdate_same _ _ _) (fun hz ↦ ?_) (fun hnz ↦ ?_)
  · have e : τ = 1 := by
      by_contra hne'
      exact ofNat_word_ne_zero (w := w) (a := τ - 1) (by omega) (by omega) hz
    subst e
    exact hT1 rfl
  · have e : 2 ≤ τ := by
      by_contra hne'
      have : τ = 1 := by omega
      subst this
      exact hnz (by simp)
    exact disp36_safe_exact (f := ty37RestN bfs) 35 1 (i := τ - 1) (cellUpdate_same _ _ _)
      (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (hT2 e)

public theorem ty37Tail_safe {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {τ : ℕ}
    (hc : Holds m 182 τ) (h1 : 1 ≤ τ) (h2 : τ ≤ 36) (hw : 182 < 2 ^ w)
    (hT1 : τ = 1 → ∀ m' : Mem w, FrameOn (fun a ↦ a = 151) m m' → SafeAtG U cv37T3d m')
    (hT2 : 2 ≤ τ → ∀ m' : Mem w, FrameOn (fun a ↦ a = 150 ∨ a = 151) m m' →
      Holds m' 151 (τ - 1) → SafeAtG U (ty37RestN bfs (τ - 1)) m') :
    SafeAtG U (ty37Tail bfs) m := by
  refine ty37Tail_safe_exact hc h1 h2 hw (fun e ↦ hT1 e _ (frame_single rfl (by omega)))
    (fun e ↦ hT2 e _ ?_ ?_)
  · exact ((frame_single rfl (by omega)).mono fun a h ↦ Or.inr h).trans
      ((frame_single rfl (by omega)).mono fun a h ↦ Or.inl h)
  · show cellUpdate _ 150 _ (BitVec.ofNat w 151) = _
    rw [cellUpdate_other _ _ (by omega) (by omega) (by decide), cellUpdate_same]

end Disp

section Discharge

set_option maxHeartbeats 400000 in

public theorem ty37TailSafe (Kof : ℕ → RoundConsts74) :
    Ty37TailSafe (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) Kof
      (ty37Tail bfs74) := by
  intro hbfs n point L Ps padS padD u j t p Sb x₃ prow o3 crow q m npos hp hpP hΔ hdep hpad
    bLo bHi pre hcrow cur jc c183
  have hSb := ty33_hSb bLo bHi
  have hbig := word_big n
  have S := ty33_slots n
  have low := low_le_seg n
  obtain ⟨-, -, -, -, ⟨K, -, -, c182, -⟩, -, -⟩ := id pre
  have σ36 := K.static.sigma_eq
  have tlt := t.isLt
  refine ty37Tail_safe (τ := (t : ℕ) + 1) c182 (by omega) (by omega) (by omega) ?_ ?_
  · intro e m' F
    have h0 : (t : ℕ) = 0 := by omega
    exact cv37T3d_safe h0 hp hSb (ty37Pre_cell151 pre hSb F)
  · intro e m' F h151
    have hpos : 0 < (t : ℕ) := by omega
    rw [Nat.add_sub_cancel, ty37RestN_eq bfs74 t]
    have WG : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
    have pre' := ty37Pre_glue pre hSb F
    obtain ⟨-, -, -, -, ⟨K', -, -, -, -⟩, -, -⟩ := id pre'
    have cur' := cur37_type33_frame hbfs cur (F.mono WG) K'.static K'.posClean
    have jc' := cell_keep_t33 F WG (by omega) (by omega) (Or.inl (by omega)) jc
    have c183' := cell_keep_t33 F WG (by omega) (by omega) (Or.inl (by omega)) c183
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have l7' := ty33_slotKeep F clist (type74_cells K.static (ty33_canonC cfacts cbd))
      fun a h ↦ by omega
    exact ty37Rest_safe hpos hp hpP hΔ hdep hpad hSb pre' l7' cfacts cbd cur' jc' c183'

end Discharge
end BeyondImp037NPTailSafe

#print axioms BeyondImp037NPTailSafe.ty33Cls_realFree
#print axioms BeyondImp037NPTailSafe.cv37T4_realFree
#print axioms BeyondImp037NPTailSafe.cv37T5_realFree
#print axioms BeyondImp037NPTailSafe.ty37Conv2_realFree
#print axioms BeyondImp037NPTailSafe.cv37T3d_realFree
#print axioms BeyondImp037NPTailSafe.stitch33_realFree
#print axioms BeyondImp037NPTailSafe.save37_realFree
#print axioms BeyondImp037NPTailSafe.body37_safe
#print axioms BeyondImp037NPTailSafe.loop37_safe
#print axioms BeyondImp037NPTailSafe.hLoop37_safe
#print axioms BeyondImp037NPTailSafe.ty37Rest_safe
#print axioms BeyondImp037NPTailSafe.cv37T3d_safe
#print axioms BeyondImp037NPTailSafe.ty37Tail_safe_exact
#print axioms BeyondImp037NPTailSafe.ty37Tail_safe
#print axioms BeyondImp037NPTailSafe.ty37TailSafe
