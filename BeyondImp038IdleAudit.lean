module

public import BeyondImp038DriverAudit
public import BeyondImp038CostSumAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Idle

section Bottom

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
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand

variable {n : ℕ}

@[expose] public def Act38 (ctx : Section74Context n) (L : StaticData74 n) (g : ℕ) : Prop :=
  ∃ p ∈ selected35 ctx L, ∃ h : g < L.G, DenseGrp L ctx.Δ ⟨g, h⟩ ∧
    L.pieceGrpStart p ≤ g ∧ g < L.pieceGrpStart p + L.pieceGrpCount p

@[expose] public def IdleOff38 (ctx : Section74Context n) (L : StaticData74 n)
    (F₀ F : CacheFamily38) : Prop :=
  ∀ t g : ℕ, ¬ Act38 ctx L g → F t g = F₀ t g

public theorem IdleOff38.refl (ctx : Section74Context n) (L : StaticData74 n) (F : CacheFamily38) :
    IdleOff38 ctx L F F := fun _ _ _ ↦ rfl

public theorem IdleOff38.trans {ctx : Section74Context n} {L : StaticData74 n}
    {F₀ F F' : CacheFamily38} (h : IdleOff38 ctx L F₀ F) (h' : IdleOff38 ctx L F F') :
    IdleOff38 ctx L F₀ F' :=
  fun t g hg ↦ (h' t g hg).trans (h t g hg)

public theorem IdleOff38.of_touch {ctx : Section74Context n} {L : StaticData74 n}
    {F F' : CacheFamily38} {t g : ℕ} (h : Touch38 F F' t g (g + 1)) (hg : Act38 ctx L g) :
    IdleOff38 ctx L F F' := by
  intro t' g' hn
  rcases h t' g' with e | ⟨-, l, u, -⟩
  · exact e
  · have e : g' = g := by omega
    subst e
    exact absurd hg hn

set_option maxHeartbeats 1000000 in

public theorem body38I_spec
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
      IdleOff38 ctx L F F' ∧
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
  have hGle := hv.pieceGrp_le p
  have hG : L.pieceGrpStart p + x < L.G := by omega
  by_cases hdg : DenseGrp L ctx.Δ ⟨L.pieceGrpStart p + x, hG⟩
  · refine MemSpec.mono (body38_spec hbfs pre src cache calls acc c181 c183 hx hp ht hΔ) ?_
    rintro k m' ⟨F', ok, touch, rest⟩
    exact ⟨F', ok, touch, IdleOff38.of_touch touch ⟨p, hp, hG, hdg, by omega, by omega⟩, rest⟩
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g, hgdef⟩ : ∃ g : Fin L.G, g = ⟨L.pieceGrpStart p + x, hG⟩ := ⟨_, rfl⟩
  have hgv : (g : ℕ) = L.pieceGrpStart p + x := by rw [hgdef]
  have hsucc := done36_succ ctx L j ((t : ℕ) + 1) p x hG
  have hdisj := done36_disj ctx L j ((t : ℕ) + 1) p x hG
  rw [← hgdef] at hsucc hdisj hdg
  have hDH := done36_sub ctx L j ((t : ℕ) + 1) p x
  have hHP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have capD : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := cap36 (hDH.trans hHP)
  have c181' : Holds m 181 g := by rw [hgv]; exact c181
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
  unfold Holds at fl
  have hle : L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
  simp only [hle, ↓reduceIte] at fl
  have he := hBatch_some_empty ctx L (j : ℕ) ((t : ℕ) + 1) p hdg
  have acc₂ : AccAt36 m₁ (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1))
        (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
        (cumRows36 ctx L u j t p v).length) := by
    rw [hsucc, sum_union36 hdisj, he, Finset.union_empty, Finset.sum_empty, Nat.add_zero]
    exact acc₁
  refine MemSpec.bind (MemSpec.iteCell_nonzero (Q := fun k m' ↦ m' = m₁ ∧ k = 4) fl
    (ofNat_word_ne_zero (by omega) (by omega))
    (MemSpec.mono (skipStmt_spec m₁) fun k m' h ↦ ⟨h.2, by rw [h.1]⟩)) ?_
  rintro k₂ m₂ ⟨rfl, rfl⟩
  have capD' : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := by
    rw [hsucc, sum_union36 hdisj, he, Finset.sum_empty]; omega
  have g₂' : Holds m₂ 181 (L.pieceGrpStart p + x) := by rw [← hgv]; exact g₁
  refine MemSpec.bind (addConstCell_spec (dst := 181) (k := 1) (a := L.pieceGrpStart p + x)
    g₂' (by omega) (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨rfl, rfl⟩
  have F₃ : FrameOn (fun a ↦ a = 181) m₂ (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) := by vr_frame
  have i₃ : Holds (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183 (i + 1) :=
    holds_frame F₃ i₁ (by omega) (by omega)
  unfold Holds at i₃
  refine MemSpec.mono (subConstCell_spec (dst := 183) (k := 1) (a := i + 1) i₃ (by omega)
    (by omega) (by omega) (by omega)) ?_
  rintro k₄ m₄ ⟨rfl, rfl⟩
  have F₄ : FrameOn (fun a ↦ a = 181 ∨ a = 183) m₂ (cellUpdate (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 - 1)))) := by vr_frame
  have W₄ : ∀ a, a = 181 ∨ a = 183 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega,
    by omega, by omega⟩
  have cc : candCost38 ctx L u j t p (L.pieceGrpStart p + x) = 0 := by
    unfold candCost38
    simp only [hG, ↓reduceDIte]
    rw [← hgdef]
    simp only [hdg, ↓reduceIte]
  refine ⟨F, cacheFamilyOK38_frame_low cache₁ F₄ fun a h ↦ misc38_low (W₄ a h),
    Touch38.refl _ _ _ _, IdleOff38.refl _ _ _,
    batchPre37_misc hbfs pre₁ F₄ W₄, acc36_misc acc₂ F₄ rfl capD' W₄, by vr_val, by vr_val,
    (F₁.mono fun a h ↦ Or.inl (Or.inl h)).trans (F₄.mono fun a h ↦ Or.inl (by omega)), by omega⟩

set_option maxHeartbeats 1000000 in

public theorem loop38I_spec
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
      IdleOff38 ctx L F₀ F ∧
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
    Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + (L.pieceGrpCount p - i)) ∧ IdleOff38 ctx L F₀ F ∧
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
    refine ⟨F₀, le_rfl, cache, ?_, IdleOff38.refl _ _ _, pre, ?_, ?_, c183, s₁, s₂, s₃, FrameOn.refl _ _, ?_⟩
    · exact Touch38.refl _ _ _ _
    · rw [Nat.sub_self]; exact acc
    · rw [Nat.sub_self, Nat.add_zero]; exact c181
    · rw [Nat.sub_self]; simp
  refine MemSpec.mono (MemSpec.whileCell_acc (slot := 183) Inv (by omega)
    (fun i m' a h ↦ by
      obtain ⟨F, hi, -, -, -, -, -, -, h183, -⟩ := h
      exact ⟨by omega, h183⟩) ?_ start) ?_
  · rintro i m₁ a ⟨F, hi, cache₁, touch₁, idle₁, pre₁, acc₁, c181₁, c183₁, s₁₁, s₂₁, s₃₁, F₁, ha⟩
    have ex : L.pieceGrpCount p - i = L.pieceGrpCount p - (i + 1) + 1 := by omega
    have calls₁ : (F t (L.pieceGrpStart p + (L.pieceGrpCount p - (i + 1)))).a ≤ 5 * zz38 n := by
      rw [touch₁.above le_rfl]; exact calls _
    refine MemSpec.mono (body38I_spec hbfs pre₁ src cache₁ calls₁ acc₁ c181₁ c183₁ (by omega) hp ht
      hΔ) ?_
    rintro k m₂ ⟨F', cache₂, touch₂, idle₂, pre₂, acc₂, c181₂, c183₂, F₂, hk⟩
    have off : ∀ q, q < 3 → ¬ (loop36W n (sv36 n + q) ∨ arenaW38 n (sv36 n + q)) :=
      fun q hq ↦ sv38_off hq
    have off0 : ¬ (loop36W n (sv36 n) ∨ arenaW38 n (sv36 n)) := by simpa using off 0 (by omega)
    refine ⟨F', by omega, cache₂, ?_, idle₁.trans idle₂, pre₂, ?_, ?_, c183₂, holds_frame F₂ s₁₁ (by omega) off0,
      holds_frame F₂ s₂₁ (by omega) (off 1 (by omega)),
      holds_frame F₂ s₃₁ (by omega) (off 2 (by omega)), F₁.trans F₂, ?_⟩
    · rw [ex, ← Nat.add_assoc]; exact touch₁.trans touch₂ (by omega) (by omega)
    · rw [ex]; exact acc₂
    · rw [ex]; exact c181₂
    · rw [ex, Finset.sum_range_succ]
      omega
  · rintro k m' ⟨a', ⟨F, -, ok, touch, idle, pre', acc', -, -, s₁', s₂', s₃', F', ha'⟩, hk⟩
    rw [Nat.sub_zero, done36_all hv] at acc'
    rw [Nat.sub_zero] at ha' touch
    exact ⟨F, ok, touch, idle, pre', acc', s₁', s₂', s₃', F', by omega⟩

set_option maxHeartbeats 1000000 in

public theorem hLoop38UI_spec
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
      IdleOff38 ctx L F₀ F ∧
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

  refine MemSpec.bind (loop38I_spec hbfs pre₅ src cache₅ calls acc₅ (by simpa using g₅) n₅ s₁₅ s₂₅
    s₃₅ hp ht hΔ) ?_
  rintro k₆ m₆ ⟨F, cache₆, touch, idle, pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, hk₆⟩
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
  refine ⟨F, cache₈, touch, idle, list₈, recS, pre₈, r175, r181, r183, r191, ?_, ?_⟩
  · have H₁ : FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m m₅ :=
      ((((G₁.trans G₂).trans G₃).trans G₄).trans G₅).mono fun a h ↦ Or.inl h
    have H₂ : FrameOn (fun a ↦ type36PortWrites n a ∨ arenaW38 n a) m₆ m₈ :=
      (G₇.trans G₈).mono fun a h ↦ Or.inl h
    exact (H₁.trans G₆).trans H₂
  · unfold hLoop38UCost
    omega

end Bottom

section TypeLvl

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037RoundType
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand BeyondImp038Type

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem ty38URestI_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec ty38URest m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      r.Ok K0 ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ ty38URestCost ctx L Ps padS padD u j t p crow r.cum +
        pot38 L p t F := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, bankL, c178, -, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have WC : ∀ a, ty33ClsW n a → type33Writes n a := fun a h ↦ (ty33ClsW_facts n a h).2.1
  have W34 : ∀ a, (ty31CW n 3 a ∨ ty31CW n 4 a) → type33Writes n a := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl (ty31CW_type n 3 a h)
    · exact Or.inl (ty31CW_type n 4 a h)
  have WS : ∀ a, stitch33Writes n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).2.2.1 h).1
  unfold ty38URest

  refine MemSpec.bind (ty37Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, -, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ WC K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have cur₁ := cur37_type33_frame hbfs cur (F₁.mono WC) K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) c183
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 (WC a h)

  refine MemSpec.bind (ty37Conv2_spec ht hp hSb base₁ sS₁ words₁ qok l2₁ l7₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oXo, oYo, lX₂, l2₂, l7₂, base₂, sS₂, words₂, F₂, hk₂⟩
  obtain ⟨K₂, -, c178₂, c182₂, c181₂⟩ := id base₂
  have cur₂ := cur37_type33_frame hbfs cur₁ (F₂.mono W34) K₂.static K₂.posClean
  have jc₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) jc₁
  have c183₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) c183₁
  have cache₂ := cacheFamilyOK38_frame_low cache₁ F₂ fun a h ↦ type33_low38 (W34 a h)
  have cellsX := type74_cells K₂.static oXo.2.1
  have cellsY := type74_cells K₂.static oYo.2.1
  have g175₂ : Holds m₂ convRCell74 (pieceGround74 ctx L p).card := oYo.2.2.2.2.2.1

  have spre := savePre37_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine MemSpec.bind (hLoop38UI_spec (Ps := Ps) (padD := padD) hbfs spre
    (denseSources38_of_ty qok cfacts) cache₂ calls g175₂ c181₂ c183₂ hp ht hΔ) ?_
  rintro k₃ m₃ ⟨F, cache₃, touch, idle, list8, recS, preL, r175, r181, r183, r191, F₃, hk₃⟩
  have off3 : ∀ a, (type36PortWrites n a ∨ arenaW38 n a) →
      (a < 8 * seg n ∨ 11 * seg n ≤ a) ∧ ¬ (16 * seg n ≤ a ∧ a < 18 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact port36_num n a h
    · have := arenaW38_num h
      omega
  have lX₃ := ty33_slotKeep F₃ lX₂ cellsX fun a h ↦ by have := (off3 a h).2; omega
  have lY₃ := ty33_slotKeep F₃ oYo.1 cellsY fun a h ↦ by have := (off3 a h).2; omega
  have bank₃ : RowList74 m₃ Sb (L.pieceRows74 p prow) := by
    obtain ⟨-, bl, -, -, -⟩ := id base₂
    exact rowList_frame F₃ bl fun a l u w ↦ by have := (off3 a w).1; omega
  have base₃ : Ty37Base ctx L u j t p Sb prow m₃ :=
    ⟨preL.cur.keep, bank₃, preL.c178, preL.c182, r181⟩
  have fH := hRows38 (u := u) (j := j) (t := t) (p := p)
  have offH : ∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h →
      restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) v = [] :=
    fun v _ hv ↦ restr36_off hv
  have fX := oXo.runsOk (routeSet33_sub ctx L j _ p _)
  have fY := oYo.runsOk (routeSet33_sub ctx L j _ p _)
  have b1 : segBase n 28 ≤ lay33Route n := by omega
  have b2 : lay33Route n + n ≤ segBase n 29 := by omega

  refine MemSpec.mono (stitch33_spec ctx L j ((t : ℕ) + 1) p preL.cur.keep.static
    (ord := ordC33 ctx u j t) fX fY fH oXo.2.2.2.1 oYo.2.2.2.1 lX₃ lY₃ list8 preL.words r175
    preL.c178 r191 b1 b2) ?_
  rintro k₄ m₄ ⟨rows, okI, okB, st₄, F₄, hk₄⟩
  have K₄ := keep37_low preL.cur.keep F₄ WS fun a h ↦ by
    have := ((ty33W_facts n a).2.2.1 h).2; omega
  have cache₄ := cacheFamilyOK38_frame_low cache₃ F₄ fun a h ↦ type33_low38 (WS a h)
  refine ⟨⟨o3, q, oX, oY, restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p), stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))⟩, F,
    rfl, rfl, rfl, rfl,
    ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fH,
      fun _ v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv, offH v hv⟩, okI, okB⟩,
    rows, recS, base₃.frame hSb F₄ WS K₄,
    cur37_type33_frame hbfs preL.cur (F₄.mono WS) K₄.static K₄.posClean,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) preL.jc,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) r183, cache₄, touch, idle, ?_, ?_⟩
  · have G₁ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m m₁ :=
      F₁.mono fun a h ↦ Or.inl (Or.inl h)
    have G₂ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₁ m₂ := F₂.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    have G₃ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₂ m₃ := F₃.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr h
    have G₄ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₃ m₄ :=
      F₄.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    exact ((G₁.trans G₂).trans G₃).trans G₄
  · dsimp only [ty38URestCost]
    omega

set_option maxHeartbeats 1000000 in

public theorem disp38RestI_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m₁ m₀ : Mem (wordWidth 96 n)}
    (hpos : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (l7 : RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m₁) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (f₀ : FrameOn (fun a ↦ a = 151) m₁ m₀) (h151 : Holds m₀ 151 (t : ℕ)) :
    MemSpec (disp36 150 151 (fun _ ↦ ty38URest) 1 35) m₀ fun k m'' ↦
      ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧ r.Ok K0 ctx L u j p t ∧
      RowList74 m'' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m'' ∧ Cur37 Ready ctx L padS u j m'' ∧
      Holds m'' 176 (j : ℕ) ∧ Holds m'' 183 x₃ ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      CacheFamilyOK38 ctx L F m'' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m₁ m'' ∧
      k + pot38 L p t F₀ ≤ disp36Over + ty38URestCost ctx L Ps padS padD u j t p crow r.cum +
        pot38 L p t F := by
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := pre.2.2.2.2.1.1.static.sigma_eq
  have tlt := t.isLt
  refine disp36_spec 35 1 h151 (by omega) (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  intro m' d F' hd
  show MemSpec ty38URest m' _
  have Fg : FrameOn (fun a ↦ a = 150 ∨ a = 151) m₁ m' :=
    (f₀.mono fun a h ↦ Or.inr h).trans (F'.mono fun a h ↦ Or.inl h)
  have WG : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
  have pre' := ty37Pre_glue pre hSb Fg
  obtain ⟨-, -, -, -, ⟨K', -, -, -, -⟩, -, -⟩ := id pre'
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  have cur' := cur37_type33_frame hbfs cur (Fg.mono WG) K'.static K'.posClean
  have jc' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) jc
  have c183' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) c183
  have l7' := ty33_slotKeep Fg l7 (type74_cells K₁.static (ty33_canonC cfacts cbd))
    fun a h ↦ by omega
  have cache' := cacheFamilyOK38_frame_low cache Fg fun a h ↦ type33_low38 (WG a h)
  refine MemSpec.mono (ty38URestI_spec (Ps := Ps) (padD := padD) hbfs hpos hp hΔ hSb pre' l7'
    cfacts cbd cur' jc' c183' cache' calls) ?_
  rintro k m'' ⟨r, F, ro3, rq, rHU, rcum, rok, l7'', recS, base'', cur'', jc'', c183'', cache'',
    touch, idle, F'', hk''⟩
  refine ⟨r, F, ro3, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recS, cache'', touch, idle,
    (Fg.mono fun a h ↦ Or.inl (Or.inl (WG a h))).trans (F''.mono fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · unfold disp36Over
    omega

set_option maxHeartbeats 1000000 in

public theorem ty38TailI_spec {cg : ℕ} {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m₁ : Mem (wordWidth 96 n)}
    (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (hcrow : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m₁) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec ty38Tail m₁ fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧ Type38Rec K0 ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m₁ m' ∧
      k + pot38 L p t F₀ ≤ ty38TailCost cg ctx L Ps padS padD u j t p crow r + pot38 L p t F := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨-, -, -, -, ⟨K₁, -, -, c182₁, -⟩, -, -⟩ := id pre
  have σ36 := K₁.static.sigma_eq
  have tlt := t.isLt
  unfold ty38Tail
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1)
    (a := (t : ℕ) + 1) c182₁) ?_
  rintro k₀ m₀ ⟨hk₀, hm₀⟩
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat _ ((t : ℕ) + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  ·
    refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty37TailOne_spec (cg := cg) h0 hp hSb pre f₀) ?_
    rintro k m' ⟨r, ro3, rq, rok, l7, base', F', eX, eY, eHU, hk'⟩
    obtain ⟨K', -, -, -, -⟩ := id base'
    have Fall : FrameOn (type33Writes n) m₁ m' := F'
    have hn0 : ¬ 0 < (t : ℕ) := by omega
    refine ⟨r, F₀, ro3, rq, Type38Rec.of_zero h0 rok ⟨eX, eY, eHU⟩, l7, base',
      cur37_type33_frame hbfs cur Fall K'.static K'.posClean,
      cell_keep_t33 Fall (fun a h ↦ h) (by omega) (by omega) (Or.inl (by omega)) jc,
      cell_keep_t33 Fall (fun a h ↦ h) (by omega) (by omega) (Or.inl (by omega)) c183,
      cacheFamilyOK38_frame_low cache Fall fun a h ↦ type33_low38 h,
      Touch38.refl _ _ _ _, IdleOff38.refl _ _ _, Fall.mono fun a h ↦ Or.inl (Or.inl h), ?_⟩
    subst hk₀
    unfold ty38TailCost
    simp only [hn0, ↓reduceIte]
    omega
  ·
    refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have h151' : Holds m₀ 151 (t : ℕ) := by
      show m₀ (BitVec.ofNat _ 151) = _
      rw [h151, Nat.add_sub_cancel]
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    refine MemSpec.mono (disp38RestI_spec (Ps := Ps) (padD := padD) (x₃ := x₃) hbfs hpos hp hΔ
      hSb pre clist cfacts cbd cur jc c183 cache calls f₀ h151') ?_
    rintro k m'' ⟨r, F, ro3, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recS, cache'',
      touch, idle, F'', hk''⟩
    refine ⟨r, F, ro3, rq, ⟨rok, fun h ↦ absurd h (by omega), fun _ ↦ rHU,
        fun _ ↦ dense_of_hu rHU, fun _ ↦ rcum, fun _ ↦ recS⟩, l7'', base'', cur'', jc'', c183'',
      cache'', touch, idle, F'', ?_⟩
    subst hk₀
    unfold ty38TailCost
    simp only [hpos, ↓reduceIte]
    omega

set_option maxHeartbeats 1000000 in

public theorem round38TypeI_spec {cg : ℕ} {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (cur : Cur37 Ready ctx L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec round38Type m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      Type38Rec (queryConsts74 Tq C C1 ε n 1000) ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ round38TypeCost cg ctx L Ps padS padD u j t p crow r +
        pot38 L p t F := by
  have hSb := ty33_hSb bLo bHi
  have K := cur.keep
  have base : Ty37Base ctx L u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have hbig := word_big n
  have low := low_le_seg n
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round38Type

  refine MemSpec.bind (ty37Front_spec rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  have cur₁ := cur37_type33_frame hbfs cur F₁ K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 h
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := fun hpos ↦ by
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    exact ⟨clist.of_same (s₁.mono (by have := ty33_slots n; omega)
      (by have := ty33_slots n; omega)), cfacts, cbd⟩

  refine MemSpec.mono (ty38TailI_spec (cg := cg) (Ps := Ps) (padD := padD) (x₃ := x₃) hbfs hp hΔ
    hSb pre hcrow₁ cur₁ jc₁ c183₁ cache₁ calls) ?_
  rintro k₂ m₂ ⟨r, F, -, rq, rec, l7, base₂, cur₂, jc₂, c183₂, cache₂, touch, idle, F₂, hk₂⟩
  refine ⟨r, F, rec, l7, base₂, cur₂, jc₂, c183₂, cache₂, touch, idle,
    (F₁.mono fun a h ↦ Or.inl (Or.inl h)).trans F₂, ?_⟩
  unfold round38TypeCost
  rw [rq]
  omega

end TypeLvl

section PieceLvl

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035Piece BeyondImp035DriverRd BeyondImp036Piece
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037RoundType
  BeyondImp037Piece BeyondImp037Param BeyondImp037NPQ5Safe
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Piece

variable {n : ℕ}

private theorem hold38 {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

@[expose] public def Round38TypeSpecI
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 ctx L → ctx.Δ ^ 2 ≤ n →
    Cur37 Ready ctx L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    CacheFamilyOK38 ctx L F₀ m → (∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    MemSpec prog m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      Type38Rec (Kof n) ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ round38TypeCost cg ctx L Ps padS padD u j t p crow r + pot38 L p t F

public theorem round38Type_meetsI {cg : ℕ} {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38TypeSpecI Ready bfs T round38Type (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg := by
  intro hbfs n ctx L Ps padS padD u j t p Sb x₃ prow crow F₀ m npos hp hΔ cur bLo bHi plist pfacts
    hcrow c178 c182 c181 jc c183 cache calls
  exact round38TypeI_spec (cg := cg) (Ps := Ps) (padD := padD) rep Cpos C1pos lin Tq hbfs npos hp
    hΔ cur bLo bHi plist pfacts hcrow c178 c182 c181 jc c183 cache calls

set_option maxHeartbeats 400000 in

public theorem pc38TypesBodyI_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpecI Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ F : CacheFamily38} {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    {tr : Fin ctx.σ → Type36Run n}
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → Type38Rec (Kof n) ctx L Ps padS padD u j p t' (tr t'))
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum))
    (cache : CacheFamilyOK38 ctx L F m) (touch : PieceTouch38 L F₀ F p t)
    (idle : IdleOff38 ctx L F₀ F)
    (calls : ∀ t' g : ℕ, (F₀ t' g).a ≤ 5 * zz38 n)
    (c182 : Holds m 182 ((t : ℕ) + 1)) (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ (rn : Type36Run n) (F' : CacheFamily38),
        Type38Rec (Kof n) ctx L Ps padS padD u j p t rn ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rn.cum) ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 ((t : ℕ) + 1 + 1) ∧ Holds m' 183 r ∧
        CacheFamilyOK38 ctx L F' m' ∧ PieceTouch38 L F₀ F' p ((t : ℕ) + 1) ∧
        IdleOff38 ctx L F₀ F' ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' ∧
        k + potP38 L p ctx.σ F ≤
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) rn + 12 +
            potP38 L p ctx.σ F' := by
  have hbig := word_big n
  have low := low_le_seg n
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨K, plist, c176, c178, c180, c181, c208⟩ := keep
  refine MemSpec.bind (hT hbfs ctx L Ps padS padD u j t p Sb (r + 1) prow (prevCum38 tr t) F m
    npos hp hΔ cur bLo bHi plist pfacts (pc38_prem t okd slot7) c178 c182 c181 c176 c183 cache
    (fun g ↦ by rw [touch.cur g]; exact calls _ _)) ?_
  rintro k₁ m₁ ⟨rn, F₁, rec, l7, base₁, cur₁, jc₁, c183₁, cache₁, touch₁, idle₁, f₁, hk₁⟩
  obtain ⟨-, lSb, c178₁, c182₁, c181₁⟩ := base₁
  have g : ∀ a v, Holds m a v → (a = 180 ∨ a = 208) → Holds m₁ a v :=
    fun a v h ha ↦ hold38 f₁ h (by omega) (fun w ↦ by
      rcases w with w | w
      · have := r36W_num n a w; omega
      · have := arenaW38_num w; omega)
  have hp1 := potP38_step (σ := ctx.σ) t.isLt touch₁ hk₁
  mstep addConstCell_spec (show Holds m₁ 182 ((t : ℕ) + 1) from c182₁)
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read c183₁)
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  have keep₁ : PieceKeep37 ctx L u j p Sb c ans prow m₁ :=
    ⟨cur₁.keep, lSb, jc₁, c178₁, g _ _ c180 (by omega), c181₁, g _ _ c208 (by omega)⟩
  have keep₂ := keep₁.frame hSb f₂ fun a h ↦ by omega
  have cur₂ := cur37_of_parts cur₁ f₂ (ready36_low hbfs cur₁.ready f₂ fun a h ↦ by omega)
    keep₂.1 fun a h ↦ by omega
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  refine ⟨rn, F₁, rec, l7.of_same (f₂.same fun a l u h ↦ by omega), keep₂, cur₂, by vr_val,
    by vr_val, cacheFamilyOK38_frame_low cache₁ f₂ (fun a h ↦ by omega), touch.step touch₁, idle.trans idle₁, ?_,
    by omega⟩
  exact (f₁.mono fun a h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr).trans
    (f₂.mono fun a h ↦ Or.inl (Or.inr h))

set_option maxHeartbeats 400000 in

public theorem pc38TypesLoopI_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpecI Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (c182 : Holds m 182 1) (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦
        ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
          16 * ctx.σ + 3 + potP38 L p ctx.σ F ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧ IdleOff38 ctx L F₀ F ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' := by
  have hbig := word_big n
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' ∧
      ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t : Fin ctx.σ, (t : ℕ) < ctx.σ - r →
          Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin ctx.σ, (t : ℕ) + 1 = ctx.σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p (ctx.σ - r) ∧ IdleOff38 ctx L F₀ F ∧
        a + potP38 L p ctx.σ F₀ ≤ ∑ i ∈ range (ctx.σ - r),
          pc38TCost cg ctx L Ps padS padD u j p tr i + 16 * (ctx.σ - r) + potP38 L p ctx.σ F)
    (by omega) (fun r m' a h ↦ ⟨by have := h.1; have := keep.1.static.sigma_eq; omega, h.2.1⟩)
    ?_ ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, keep₁, cur₁, f₁, tr, F, okd, slots, cache₁, touch₁, idle₁, ha⟩
    have hlt : ctx.σ - (r + 1) < ctx.σ := by omega
    refine MemSpec.mono (pc38TypesBodyI_spec hT hbfs ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp
      hΔ bLo bHi pfacts keep₁ cur₁ (tr := tr) (fun t' h ↦ okd t' h)
      (fun t' h ↦ slots t' h) cache₁ touch₁ idle₁ calls h182 h183) ?_
    rintro k m₂ ⟨rn, F₂, ok, l7, keep₂, cur₂, h182', h183', cache₂, touch₂, idle₂, f₂, cost⟩
    have e1 : ctx.σ - r = ctx.σ - (r + 1) + 1 := by omega
    refine ⟨by omega, h183', ?_, keep₂, cur₂, f₁.trans f₂,
      Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn, F₂, ?_, ?_, cache₂, ?_, idle₂, ?_⟩
    · rw [e1]; exact h182'
    · intro t'' h''
      by_cases hq : t'' = ⟨ctx.σ - (r + 1), hlt⟩
      · subst hq; rw [Function.update_self]; exact ok
      · rw [Function.update_of_ne hq]
        refine okd t'' ?_
        have : (t'' : ℕ) ≠ ctx.σ - (r + 1) := fun e ↦ hq (Fin.ext e)
        omega
    · intro t'' h''
      have hq : t'' = ⟨ctx.σ - (r + 1), hlt⟩ :=
        Fin.ext (by show (t'' : ℕ) = ctx.σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact l7
    · rw [e1]; exact touch₂
    · rw [e1, Finset.sum_range_succ]
      have same : ∑ i ∈ range (ctx.σ - (r + 1)),
          pc38TCost cg ctx L Ps padS padD u j p
            (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) i =
          ∑ i ∈ range (ctx.σ - (r + 1)), pc38TCost cg ctx L Ps padS padD u j p tr i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hiσ : i < ctx.σ := by omega
        unfold pc38TCost
        simp only [hiσ, ↓reduceDIte]
        rw [prevCum38_update tr ⟨i, hiσ⟩ ⟨ctx.σ - (r + 1), hlt⟩ rn
          (by show i < ctx.σ - (r + 1); omega), Function.update_of_ne (fun e ↦ absurd
            (congrArg Fin.val e) (by show ¬ (i = ctx.σ - (r + 1)); omega))]
      have last : pc38TCost cg ctx L Ps padS padD u j p
          (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) (ctx.σ - (r + 1)) =
          round38TypeCost cg ctx L Ps padS padD u j ⟨ctx.σ - (r + 1), hlt⟩ p
            (prevCum38 tr ⟨ctx.σ - (r + 1), hlt⟩) rn := by
        unfold pc38TCost
        simp only [hlt, ↓reduceDIte, Function.update_self]
        exact round38TypeCost_update_self cg ctx L Ps padS padD u j p tr _ rn
      rw [same, last]
      omega
  · refine ⟨le_rfl, c183, by rw [Nat.sub_self]; exact c182, keep, cur, FrameOn.refl _ _,
      fun _ ↦ pc36Empty, F₀, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega),
      cache, PieceTouch38.refl _ _ _ _, IdleOff38.refl _ _ _, ?_⟩
    simp
  · rintro k m' ⟨a', ⟨-, -, h182, keep', cur', f', tr, F, okd, slots, cache', touch', idle', ha⟩, hk⟩
    rw [Nat.sub_zero] at okd slots ha h182 touch'
    rw [pc38TCost_sum] at ha
    exact ⟨tr, F, fun t ↦ okd t t.isLt, slots (lastType ctx) (lastType_succ ctx), by omega, keep',
      cur', h182, cache', touch', idle', f'⟩

set_option maxHeartbeats 400000 in

public theorem pc38TypesI_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpecI Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec (pcTypes typeProg) m fun k m' ↦
        ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
          16 * ctx.σ + 9 + potP38 L p ctx.σ F ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧ IdleOff38 ctx L F₀ F ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  have cur₁ := cur37_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache f₀ fun a h ↦ by omega
  refine MemSpec.mono (pc38TypesLoopI_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi
    pfacts keep₁ cur₁ cache₁ calls (by vr_read) (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, F, ok, l7, cost, keep', cur', h182, cache', touch', idle', f'⟩
  exact ⟨tr, F, ok, l7, by omega, keep', cur', h182, cache', touch', idle',
    (f₀.mono fun a h ↦ Or.inl (by unfold typesW36; omega)).trans f'⟩

@[expose] public def pc38PostI (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (c ans : ℕ) (F₀ : CacheFamily38)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (tr : Fin ctx.σ → Type36Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) (F : CacheFamily38),
      (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
      (∀ s ∈ L.piece p ∩ L.bd,
        RunsOk31 (ordC33 ctx u j (lastType ctx))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (o13 s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      (∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v) ∧
      (∀ v ∈ L.piece p,
        RunsOk31 (ordC33 ctx u j (lastType ctx))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p next) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p next)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Cur37 Ready ctx L padS u j m' ∧
      CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧ IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m' ∧
      k + potP38 L p ctx.σ F₀ ≤
        piece38Cost cg ctx L Ps padS padD u j p tr bdCost next + potP38 L p ctx.σ F

@[expose] public def Round38PieceSpecI
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 ctx L → ctx.Δ ^ 2 ≤ n →
    Cur37 Ready ctx L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    MemSpec prog m (pc38PostI Ready Kof cg ctx L Ps padS padD u j p c ans F₀ m)

set_option maxHeartbeats 400000 in

public theorem pc38BackI {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (ha : ReadyAnsFrame74 Ready)
    {Kof : ℕ → RoundConsts74} {cg : ℕ} (hcg : 2000 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans K : ℕ} {F₀ F : CacheFamily38}
    {m m₃ : Mem (wordWidth 96 n)}
    {tr : Fin ctx.σ → Type36Run n} {o13 : Fin n → List (ℕ × ℕ)}
    (st : Static74 m ctx L) (cur₃ : Cur37 Ready ctx L padS u j m₃)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176 : Holds m₃ 176 j) (h178 : Holds m₃ 178 p) (h180 : Holds m₃ 180 c)
    (h208 : Holds m₃ 208 ans) (r175 : Holds m₃ 175 (pieceGround74 ctx L p).card)
    (okT : ∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t))
    (cn13 : ∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
      ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr13 : ∀ v ∈ L.piece p ∩ L.bd, LocalRuns (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o13 v))
    (l7 : RowList74 m₃ (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum))
    (l9 : RowList74 m₃ (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p
      (ordC33 ctx u j (lastType ctx)) o13)))
    (cache₃ : CacheFamilyOK38 ctx L F m₃) (touch : PieceTouch38 L F₀ F p ctx.σ)
    (idle : IdleOff38 ctx L F₀ F)
    (F3 : FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m₃)
    (hK : K + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
        16 * ctx.σ + 9 + potP38 L p ctx.σ F +
        (conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd)
          (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s + 704 * (L.piece p).card + 221)) :
    MemSpec (.seq pc31Merge pcFinish) m₃ fun k m' ↦
      pc38PostI Ready Kof cg ctx L Ps padS padD u j p c ans F₀ m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  have kp₃ := cur₃.keep
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨outA, hA⟩ : ∃ x, x = (tr (lastType ctx)).cum := ⟨_, rfl⟩
  obtain ⟨outB, hB⟩ : ∃ x, x = step13Row74 ctx L j p (ordC33 ctx u j (lastType ctx)) o13 :=
    ⟨_, rfl⟩
  rw [← hA] at l7
  rw [← hB] at l9
  have cumOk : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((lastType ctx : ℕ) + 1)) v)
      (outA v) := by
    rw [hA]; exact (okT (lastType ctx)).ok.cum
  have ls := lastType_succ ctx
  have shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb, hB]; exact step13Row74_shape (cn13 v hv).1 (cn13 v hv).2
    · rw [ite_eq_right hb]
      obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have lrAll : ∀ v ∈ L.piece p, LocalRuns (ordC33 ctx u j (lastType ctx)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ctx.σ) v) (if v ∈ L.bd then outB v else outA v) := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb, hB]
      unfold step13Row74
      rw [ite_eq_left hb]
      exact (clipRow74_step13 ctx L j p v (ordC33 ctx u j (lastType ctx)) (cn13 v hv).1.1
        (canonicalRuns_sorted (cn13 v hv).1) (lr13 v (Finset.mem_inter.mpr ⟨hv, hb⟩))).1
    · rw [ite_eq_right hb]
      have h := (cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)).2.2
      rw [ls] at h
      exact h
  have st₃ := kp₃.static
  have r0₃ : Holds m₃ 202 (ctx.E - 4 * ctx.Δ) := st₃.dirs.r0

  refine MemSpec.bind (pc31Merge_spec st₃ j p outA outB shape l7 l9 cLo cHi hjw h176
    h178 h180 r175) ?_
  rintro k₆ m₆ ⟨bankList, ptr, h156, h153, h159, f₆, cost₆⟩
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  obtain ⟨cN, -, -⟩ := st.sizes
  have pL := p.isLt
  have off6 : ∀ a, a = 176 ∨ a = 180 ∨ a = 202 ∨ a = 208 →
      ¬ ((128 ≤ a ∧ a < 176) ∨ a = regionBase n (bank74 (j + 1)) + p ∨
        (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
        (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) := fun a h hw ↦ by
    unfold bankTable74 at cLo
    omega
  have lenG : (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v).length =
      (L.piece p).card := L.pieceRows74_length p _
  have hdr := bankList.header (i := (L.pieceRows74 p fun v ↦
    if v ∈ L.bd then outB v else outA v).length) le_rfl
  have bfit := bankList.2.1
  rw [lenG] at hdr bfit
  have flagLe : nfFlag74 (pieceGround74 ctx L p).card
      (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ≤ 1 := by
    unfold nfFlag74; split_ifs <;> omega

  refine MemSpec.mono (pcFinish_spec (by omega) (by omega) (by omega) (by omega) rF hans flagLe
    h156 h153 (hold38 f₆ h180 (by omega) (off6 _ (by omega))) hdr h159
    (hold38 f₆ r0₃ (by omega) (off6 _ (by omega)))
    (hold38 f₆ h176 (by omega) (off6 _ (by omega)))
    (hold38 f₆ h208 (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have W67 : ∀ a, ((128 ≤ a ∧ a < 176) ∨ a = regionBase n (bank74 (j + 1)) + p ∨
      (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
      (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) →
      a < 192 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n) := fun a h ↦ by
    unfold bankTable74 at cLo
    omega
  have kp₆ : Keep37 ctx L u j m₆ := keep37_piece kp₃ f₆ fun a h ↦ by
    have := W67 a h; omega
  have kp₇ : Keep37 ctx L u j m₇ := keep37_piece kp₆ f₇ fun a h ↦ by omega
  have cur₆ := cur37_of_parts cur₃ f₆
    (ready36_low hbfs cur₃.ready f₆ fun a h ↦ by have := W67 a h; omega) kp₆
    fun a h ↦ by have := W67 a h; omega
  have cur₇ := cur37_of_parts cur₆ f₇ (ready36_ans ha cur₆.ready f₇ fun a h ↦ by omega) kp₇
    fun a h ↦ by omega
  have cache₆ := cacheFamilyOK38_frame_low cache₃ f₆ fun a h ↦ by have := W67 a h; omega
  have cache₇ := cacheFamilyOK38_frame_low cache₆ f₇ fun a h ↦ by omega
  refine ⟨tr, o13, bdBound74 ctx L j p o13, fun v ↦ if v ∈ L.bd then outB v else outA v, F, okT,
    fun s hs ↦ ⟨(cn13 s (Finset.mem_inter.mp hs).1).1, (cn13 s (Finset.mem_inter.mp hs).1).2,
      lr13 s hs⟩, fun s _ ↦ le_rfl, fun v hv ↦ by
      beta_reduce; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2, hA],
    fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2, lrAll v hv⟩,
    (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), ?_, ?_, cur₇, cache₇, touch, idle, ?_, ?_⟩
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦
      if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · refine F3.trans ((f₆.mono fun a h ↦ Or.inl (Or.inl (Or.inl ?_))).trans
      (f₇.mono fun a h ↦ Or.inl (Or.inl (Or.inl ?_))))
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      have e27 : segBase n 27 = 27 * seg n := rfl
      omega
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      omega
  · have gLe : ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length ≤
        100 * ∑ v ∈ L.piece p, (if v ∈ L.bd then outB v else outA v).length := by
      rw [Finset.mul_sum]
    have hP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
    have arith := pc33_cost_le hP hcg gLe
    rw [← σ36] at arith
    have small : 16 * ctx.σ ≤ (cg * (n + 1) + 16) * ctx.σ :=
      Nat.mul_le_mul_right _ (by omega)
    have eS : cv33SetCost = 200 := rfl
    show K + (k₆ + k₇) + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
        round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
        conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd)
          (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          (if v ∈ L.bd then outB v else outA v).length) + potP38 L p ctx.σ F
    omega

set_option maxHeartbeats 400000 in

public theorem round38PieceOfI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpecI Ready bfs T typeProg Kof cg) (hcg : 2000 ≤ cg) :
    Round38PieceSpecI Ready bfs T (piece38Of typeProg) Kof cg := by
  intro hbfs ha n ctx L Ps padS padD u j p Sb c ans prow F₀ m c176 hans npos hp hΔ
    cur bLo bHi plist pfacts cLo cHi c178 c181 c180 c208 cache calls
  have hbig := word_big n
  have K := cur.keep
  have σ36 := K.static.sigma_eq
  have st := K.static
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨rF, hjw⟩ := pc_rFits35 st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep37 ctx L u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece38Of piece37Of pieceWith

  refine MemSpec.bind (pc38TypesI_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi pfacts
    keep0 cur cache calls) ?_
  rintro k₁ m₁ ⟨tr, F, okT, l7, cost₁, keep₁, cur₁, c182₁, cache₁, touch₁, idle₁, f₁⟩
  obtain ⟨K₁, plist₁, h176₁, h178₁, h180₁, h181₁, h208₁⟩ := keep₁
  have cumOk := (okT (lastType ctx)).ok.cum
  have cumBd := (okT (lastType ctx)).ok.cum_bd
  have cumShape : ∀ v ∈ L.piece p, CanonicalRuns ((tr (lastType ctx)).cum v) ∧
      ∀ x ∈ (tr (lastType ctx)).cum v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cumBd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have cells7 := type74_cells st cumShape

  refine MemSpec.bind (cv37P2_spec K₁ hp (le_trans (Nat.le_add_right _ _) bLo)
    bHi plist₁ pfacts h178₁ c182₁ h181₁) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, lr13, -, scr13, r13, st₂, -⟩, K₂, f₂, cost₂⟩
  have g2 : ∀ a v, Holds m₁ a v → ((176 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₂ a v :=
    fun a v h ha ↦ hold38 f₂ h (by omega) (fun hw ↦ by have := cw2_num n a hw; omega)
  have l7₂ := l7.of_same (f₂.same fun a l u h ↦ by have := cw2_num n a h; omega)
  have cur₂ := cur37_type33_frame hbfs cur₁ (f₂.mono fun a h ↦ Or.inl (ty31CW_type n 2 a h))
    K₂.static K₂.posClean
  have cache₂ := cacheFamilyOK38_frame_low cache₁ f₂ fun a h ↦
    type33_low38 (Or.inl (ty31CW_type n 2 a h))

  refine MemSpec.bind (pc31Step13_spec st₂ j p (ordC33 ctx u j (lastType ctx)) o13 cn13 l13
    (by omega) (g2 _ _ h176₁ (by omega)) (g2 _ _ h178₁ (by omega)) scr13) ?_
  rintro k₃ m₃ ⟨l9, st₃, f₃, cost₃⟩
  have W3 : ∀ a, ((128 ≤ a ∧ a < 175) ∨ s13W31 n a) →
      (128 ≤ a ∧ a < 175) ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
        (22 * seg n ≤ a ∧ a < 23 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl h
    · exact s13W31_num n a h
  have kp₃ : Keep37 ctx L u j m₃ := keep37_piece K₂ f₃ fun a h ↦ by have := W3 a h; omega
  have cur₃ := cur37_of_parts cur₂ f₃
    (ready36_low hbfs cur₂.ready f₃ fun a h ↦ by have := W3 a h; omega) kp₃
    fun a h ↦ by have := W3 a h; omega
  have cache₃ := cacheFamilyOK38_frame_low cache₂ f₃ fun a h ↦ by have := W3 a h; omega
  have g3 : ∀ a v, Holds m₂ a v → ((175 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₃ a v :=
    fun a v h ha ↦ hold38 f₃ h (by omega) (fun hw ↦ by have := W3 a hw; omega)
  have l7₃ := l7₂.of_same (f₃.same fun a l u h ↦ by have := W3 a h; omega)
  have F3 : FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m₃ :=
    (f₁.mono fun a h ↦ h.imp_left (typesW36_piece n j p c a)).trans
      ((f₂.mono fun a h ↦ Or.inl (Or.inl (cw2_piece n j p c a h))).trans
        (f₃.mono fun a h ↦ Or.inl (Or.inl (s13W_piece33 n j p c a h))))

  refine MemSpec.mono (pc38BackI (K := k₁ + (k₂ + k₃)) hbfs ha hcg st cur₃ hans cLo cHi rF hjw
    (g3 _ _ (g2 _ _ h176₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h178₁ (by omega)) (by omega))
    (g3 _ _ (g2 _ _ h180₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h208₁ (by omega)) (by omega))
    (g3 _ _ r13 (by omega)) okT cn13 lr13 l7₃ l9 cache₃ touch₁ idle₁ F3 (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + (k₂ + k₃) + k by omega]

public theorem piece38I_spec {cg : ℕ} (hcg : 2000 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38PieceSpecI Ready bfs T piece38 (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg :=
  round38PieceOfI_spec (round38Type_meetsI rep Cpos C1pos lin Tq Ready bfs T) hcg

end PieceLvl

section DriverLvl

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw BeyondImp033Piece
  BeyondImp033Views BeyondImp033Charge BeyondImp033Classify BeyondImp033Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035DriverRd BeyondImp035Spec
  BeyondImp035Flags BeyondImp035Driver31 BeyondImp035Driver
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Call BeyondImp036Type
  BeyondImp036RoundType BeyondImp036Piece BeyondImp036Sparse BeyondImp036Driver
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger BeyondImp037ConvCharge BeyondImp037Batch
  BeyondImp037Sparse BeyondImp037RoundType BeyondImp037Piece BeyondImp037Driver
  BeyondImp038Arena BeyondImp038NsLayout BeyondImp038DenseCallSpec BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Piece BeyondImp038NsInit BeyondImp038Driver

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem dr38LargeI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpecI Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {ctx : Section74Context n}
    {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    {F₀ : CacheFamily38}
    (npos : 0 < n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hp : p ∈ selected35 ctx L) (cur : Cur37 Ready ctx L (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 ctx L m (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec (dr31Large pieceProg) m fun k m' ↦ ∃ (X : Piece36Run ctx) (F : CacheFamily38),
      Piece38Ok (Kof n) ctx L u j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p X.next) ∧
      Holds m' 180 (c + pieceCells36 L p X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Cur37 Ready ctx L (fun _ _ ↦ []) u j m' ∧
      CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧ IdleOff38 ctx L F₀ F ∧
      FrameOn (fun a ↦ dr36LW n j p c a ∨ arenaW38 n a) m m' ∧
      k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p X +
        ((if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200 else 0) + 133 * n + 600) +
        potP38 L p ctx.σ F := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have nv : regionBase n .next = 10 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have pc := p.isLt
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  unfold dr31Large
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  ·
    have c0 : Holds m 176 0 := by
      have h := h176
      rw [hj0] at h
      exact h
    have ow : OrderWords31 m (lay31OrdSlot n 0) (prevOrder33 ctx u j) := K.orders.1
    refine MemSpec.bind (rd_ite_zero (Q := fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn (dr38W0 n) m m' ∧ k ≤ 169 * n + 185 * (L.piece p).card + 618) c0 ?_ (by omega)) ?_
    · refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · unfold dr38W0; omega
      · unfold dr38W0; omega
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, -, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ dr38W0 n a := fun a ha ↦ by
      unfold dr38W0; omega
    have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
      unfold dr38W0 at h; omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by unfold dr38W0 at h; omega
    refine MemSpec.mono (hP hbfs ha ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ) F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hΔ cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 (prevOrder33 ctx u j) v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega))) cache₁ calls) ?_
    rintro k m' ⟨tr, o13, bd, next, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', cache', touch', idle',
      h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, F, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', cache', touch', idle',
      ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans
        (h15.mono fun a h ↦ h.imp_left fun h ↦ piece36Writes_sub_dr36LW h)
      unfold dr38W0 at h
      left
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_left hj0]
      have : k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p ⟨tr, o13, bd, next⟩ +
          potP38 L p ctx.σ F := h16
      omega
  ·
    have hjw : (j : ℕ) < 2 ^ wordWidth 96 n := by
      have := j.isLt
      have hΔ' := selected35_delta_le_n st.valid.bd_inj hp
      have hr : ctx.rounds = 5 * ctx.Δ + 1 := rfl
      omega
    obtain ⟨o, row, hptr, oLo, oHi, lst, facts⟩ := hbank hjpos p hp
    obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
    have d233 : Holds m 233 (regionBase n .persist) := dB .persist
    have d234 : Holds m 234 (regionBase n .next) := dB .next
    have bj := rd_bankBase n j
    unfold bankTable74 at oLo
    refine MemSpec.bind (rd_ite_nonzero (Q := fun k m' ↦
      Holds m' 181 ((if (j : ℕ) % 2 = 0 then regionBase n .persist else regionBase n .next) + o) ∧
      FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k ≤ 70) h176 hjpos hjw
      (rdLoad_spec (o := o) (by omega) hjw (by omega) (by omega) (by omega)
        (by omega) h176 h178 d233 d234 (by rw [← bj]; exact hptr)) (by omega)) ?_
    rintro k₁ m₁ ⟨k₀, rfl, h181, F₁, ck₁⟩
    rw [← bj] at h181
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
      omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
    refine MemSpec.mono (hP hbfs ha ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hΔ
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega)) cache₁ calls) ?_
    rintro k m' ⟨tr, o13, bd, next, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', cache', touch', idle',
      h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, F, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', cache', touch', idle',
      ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans
        (h15.mono fun a h ↦ h.imp_left fun h ↦ piece36Writes_sub_dr36LW h)
      left
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_right (by omega)]
      have : k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p ⟨tr, o13, bd, next⟩ +
          potP38 L p ctx.σ F := h16
      omega

section loopI

@[expose] public def RdInv38I (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgP : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n))
    (F₀ : CacheFamily38) (r : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Cur37 Ready ctx L (fun _ _ ↦ []) u j m ∧ FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m ∧
  ∃ (D : Fin L.count → Piece36Run ctx) (F : CacheFamily38),
    RdDone38 (Kof n) ctx L u j D (L.count - r) m ∧
    Holds m 180 (rdOff36 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces35 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    CacheFamilyOK38 ctx L F m ∧ RoundTouch38 L F₀ F (donePieces35 ctx L (L.count - r)) ∧
    IdleOff38 ctx L F₀ F ∧
    a + potR38 L ctx.σ F₀ ≤ ∑ q ∈ donePieces35 ctx L (L.count - r),
      (piece38Bound cgP ctx L u j q (D q) + rdGlue31 L j q) + 101 * (L.count - r) +
      potR38 L ctx.σ F

variable {ctx : Section74Context n} {L : StaticData74 n}

set_option maxHeartbeats 1000000 in

public theorem dr38BodyI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpecI Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38}
    (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv38I Ready Kof cgP ctx L u j ans mv F₀ (r + 1) m a) :
    MemSpec (dr35Body pieceProg) m fun k m' ↦
      RdInv38I Ready Kof cgP ctx L u j ans mv F₀ r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, cur, Fm, D, F, done, h180, h208, cache, touch, idle, hacc⟩ := inv
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have K := cur.keep
  have st := K.static
  have hv := st.valid
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 hacc touch
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have e1 : L.count - r = p0 + 1 := by omega
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold Fm v176 (by omega) fun h ↦ h.elim
    (fun h ↦ (rdWL36_off h).1 (by omega)) (fun h ↦ by rw [arenaW38_iff] at h; omega)
  have hcells : ∀ q ∈ donePieces35 ctx L p0, pieceCells36 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid ctx q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces35 ctx L p0 := pp ▸ rd_not_mem_done_self35 p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces35 ctx L p0) notp
    (fun q ↦ pieceCells36 L q (D q)) hcells (c := rdOff36 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr35Body
  refine MemSpec.bind (rdFlag35_spec st hΔn p c178) ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
    omega
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
  have FW₁ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₁ :=
    Fm.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
  by_cases hl : p ∈ selected35 ctx L
  ·
    rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 ctx L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 ctx L m₁ (bank74 j) (prevOrder33 ctx u j)
        (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩)
          (fun h ↦ by rw [arenaW38_iff] at h; omega)) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    have calls : ∀ t g : ℕ, (F t g).a ≤ 5 * zz38 n := fun t g ↦
      calls38_of_round (j := j) (touch.calls_le hcalls t g) hΔ h32
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (dr38LargeI_spec hP hbfs ha npos hΔ hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans'
        cache₁ calls)
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, F', ok, hptr, lst, h180₂, h208₂, cur₂, cache₂, ptouch, pidle, F₂, ck₂⟩
    have nA : ∀ a, a < 36 * seg n → ¬ arenaW38 n a := fun a h ha ↦ by
      rw [arenaW38_iff] at ha; omega
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega)
        fun h ↦ h.elim dr36LW_ctl.1 (nA _ (by omega))
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega)
        fun h ↦ h.elim dr36LW_ctl.2 (nA _ (by omega))
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega) h178₂ h179₂) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have eqD : ∀ q ∈ donePieces35 ctx L p0, Function.update D p X q = D q := fun q hq ↦
      Function.update_of_ne (f := D) (v := X) (fun e : q = p ↦ notp (e ▸ hq))
    have eX : Function.update D p X p = X := Function.update_self (f := D) p X
    have doneEq : donePieces35 ctx L (L.count - r) = insert p (donePieces35 ctx L p0) := by
      rw [e1, ← pp]
      exact rd_done_succ_large35 hl
    have off1 : rdOff36 (Function.update D p X) (L.count - r) =
        rdOff36 D p0 + pieceCells36 L p X := by
      unfold rdOff36
      rw [doneEq, Finset.sum_insert notp, eX, Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq]]
      omega
    have pn : (p : ℕ) < seg n := by omega
    have FW₃ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₃ :=
      (FW₁.trans (F₂.mono fun a h ↦ h.imp_left (dr36LW_sub pn))).trans
        (F₃.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
    have cur₃ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₃ := cur37_glue hbfs cur₂ F₃
      fun a h ↦ by omega
    have cache₃ := cacheFamilyOK38_frame_low cache₂ F₃ fun a h ↦ by omega
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, Function.update D p X, F',
      ?_, ?_, ?_, cache₃, ?_, idle.trans pidle, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          (dr36LW n j p (rdOff36 D p0) a ∨ arenaW38 n a) ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have bigB : 256 ≤ regionBase n (bank74 (j + 1)) := by omega
      have old := rd_done_frame38 done W13 cN (by omega) (by omega)
        (fun q hq h ↦ by
          have hq1 := (rd_mem_done35.mp hq).2
          have hq2 := q.isLt
          rcases h with h | (h | h) | h
          · omega
          · exact dr36LW_off_ptr (by omega) (fun e ↦ by rw [e] at hq1; omega) cLo h
          · exact nA _ (by omega) h
          · omega)
        (fun a l u h ↦ by
          unfold bankTable74 at l
          rcases h with h | (h | h) | h
          · omega
          · exact dr36LW_off_list (by omega) (by omega) l u h
          · exact nA _ (by omega) h
          · omega)
      intro q hq
      rw [doneEq, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have offEq : rdOff36 (Function.update D q X) q = rdOff36 D p0 := by
          rw [pp]
          exact rd_off_congr36 eqD
        rw [eX, offEq]
        have := q.isLt
        exact ⟨ok, rd_hold F₃ hptr (by omega) (by omega),
          lst.of_same (F₃.same fun a l u ↦ by omega)⟩
      · obtain ⟨ok', hh, ls⟩ := old q hq
        have sub : ∀ q' ∈ donePieces35 ctx L q, Function.update D p X q' = D q' := fun q' hq' ↦
          eqD q' (rd_mem_done35.mpr ⟨(rd_mem_done35.mp hq').1, by
            have := (rd_mem_done35.mp hq').2
            have := (rd_mem_done35.mp hq).2
            omega⟩)
        rw [rd_off_congr36 sub, eqD q hq]
        exact ⟨ok', hh, ls⟩
    · rw [off1]
      exact rd_hold F₃ h180₂ (by omega) (by omega)
    · rw [doneEq, Finset.sup_insert]
      have e : max ans (pieceReadout74 ctx L j p ⊔ (donePieces35 ctx L p0).sup
          (pieceReadout74 ctx L j)) = max (max ans ((donePieces35 ctx L p0).sup
          (pieceReadout74 ctx L j))) (pieceReadout74 ctx L j p) := by omega
      rw [e]
      exact rd_hold F₃ h208₂ (by omega) (by omega)
    · rw [doneEq]
      exact touch.step hv notp ptouch
    · have hR := potR38_step hv ptouch ck₂
      rw [doneEq, Finset.sum_insert notp, eX,
        Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq], e1]
      have gp : rdGlue31 L j p = (if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200
          else 0) + 133 * n + 700 := rfl
      omega
  ·
    rw [ite_eq_right hl] at h150
    refine MemSpec.bind (rd_ite_zero h150 (skipStmt_spec m₁) (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, rfl, rfl⟩
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega)
      (rd_hold F₁ h178 (by omega) (by omega)) (rd_hold F₁ h179 (by omega) (by omega))) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have doneEq : donePieces35 ctx L (L.count - r) = donePieces35 ctx L p0 := by
      rw [e1, ← pp]
      exact rd_done_succ_small35 hl
    have offEq : rdOff36 D (L.count - r) = rdOff36 D p0 := by
      unfold rdOff36
      rw [doneEq]
    have FW₃ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
    have cur₃ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₃ := cur37_glue hbfs cur₁ F₃
      fun a h ↦ by omega
    have cache₃ := cacheFamilyOK38_frame_low cache₁ F₃ fun a h ↦ by omega
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, D, F, ?_, ?_, ?_, cache₃, ?_, idle,
      ?_⟩
    · have old := rd_done_low38 done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone38 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]; exact touch
    · rw [doneEq]
      omega

public theorem dr38LoopI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpecI Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38}
    (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv38I Ready Kof cgP ctx L u j ans mv F₀ L.count m 0) :
    MemSpec (whileCell 179 (dr35Body pieceProg)) m fun k m' ↦
      ∃ a', RdInv38I Ready Kof cgP ctx L u j ans mv F₀ 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv38I Ready Kof cgP ctx L u j ans mv F₀) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.keep.static.valid.count_le; have := h.1; omega,
      h.2.1⟩)
    (fun i m' a h ↦ dr38BodyI_spec hP hbfs ha npos h32 hΔ hΔn hans v176 vbank hcalls h) inv0

end loopI

@[expose] public def Round38DriverSpecAtI
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → ctx.Δ ^ 2 ≤ n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState36 Ready ctx L raw u j ans m →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ j) →
    MemSpec prog m fun k m' ↦
      RoundState36 Ready ctx L raw u j' (max ans (roundReadout35 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧
      FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (D : Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (D p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ RoundTouch38 L F₀ F (selected35 ctx L) ∧ IdleOff38 ctx L F₀ F ∧
        k + potR38 L ctx.σ F₀ ≤ round38MachineCost cgV cgP T ctx L u j D + potR38 L ctx.σ F

set_option maxHeartbeats 1000000 in

public theorem round38DriverOfI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round37ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round38PieceSpecI Ready bfs T pieceProg Kof cgP) :
    Round38DriverSpecAtI Ready bfs T Kof (round38DriverOf viewsProg bfs pieceProg) cgV cgP := by
  intro hbfs hR n ctx L raw u j j' ans F₀ m h32 hΔ hj hj' h176 hans rs cache hcalls
  have npos : 0 < n := by omega
  have hΔn : ctx.Δ ≤ n := delta_le_of_sq_le hΔ
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s1 : segBase n 1 = 1 * seg n := rfl
  have s4 : segBase n 4 = 4 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have o29 : lay31Ord n = 29 * seg n := rfl
  have e208 : dir74Ans = 208 := rfl
  have dr33 : lay33Draws n = 27 * seg n := rfl
  have top := dr_top n
  have banks := rd_banks n j
  have hd := depth36_of_state rs npos
  have nA : ∀ a, a < 36 * seg n → ¬ arenaW38 n a := fun a h ha ↦ by
    rw [arenaW38_iff] at ha; omega
  unfold round38DriverOf round37DriverOf

  refine MemSpec.bind (hV hbfs ctx L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, K0, FV, ckV⟩
  have cN := rsV.static.valid.count_le
  have hv := rsV.static.valid
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)
  have cacheV := cacheFamilyOK38_frame_low cache FV fun a h ↦
    BeyondImp038Driver.round31_low38 (views31_round31_38 h)

  refine MemSpec.bind (sparseCache37_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
  have cacheC := cacheFamilyOK38_frame_low cacheV FC fun a h ↦
    BeyondImp038Driver.round31_low38 (sparseCache36Writes_facts h).1
  have stC := curC.keep.static
  obtain ⟨dN, -, -, -, -⟩ := stC.dirs.dir
  have d204 : Holds mc 204 L.count := stC.dirs.pieces
  have d193 : Holds mc 193 n := dN
  have c176 : Holds mc 176 j := keepC 176 j le_rfl (by norm_num) (by norm_num) (by norm_num) v176
  have c208 : Holds mc 208 ans :=
    keepC 208 ans (by norm_num) (by norm_num) (by norm_num) (by norm_num) rsV.answer
  have bankC : 0 < (j : ℕ) → BankRows35 ctx L mc (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v) := fun hjp ↦
    rd_bankRows_frame35 (rsV.persist hjp) FC
      (fun a l u h ↦ (sparseCache36Writes_facts h).2.2.2.2.1 ⟨by omega, by omega⟩) (by omega) cN

  refine MemSpec.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega)))
  have curI : Cur37 Ready ctx L (fun _ _ ↦ []) u j mI := cur37_glue hbfs curC FI fun a h ↦ by
    omega
  have cacheI := cacheFamilyOK38_frame_low cacheC FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv38I Ready Kof cgP ctx L u j ans mc F₀ L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy ctx, F₀, ?_, ?_, ?_, cacheI, RoundTouch38.refl _ _ _,
      IdleOff38.refl _ _ _, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero35] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff36
      rw [rd_done_zero35, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero35, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · rw [Nat.sub_self, rd_done_zero35, Finset.sum_empty]

  refine MemSpec.bind (dr38LoopI_spec hP hbfs hR npos h32 hΔ hΔn hans c176 bankC hcalls inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, curL, FL, D, F, done, -, h208L, cacheL, touchL, idleL, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count35] at h208L ha touchL
  have KL := curL.keep
  have stL := KL.static
  have hσ := stL.sigma_eq
  have done' : ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (D p) ∧
      Holds mL (regionBase n (bank74 (j + 1)) + p) (rdOff36 D p) ∧
      RowList74 mL (regionBase n (bank74 (j + 1)) + rdOff36 D p)
        (L.pieceRows74 p (D p).next) := fun p hp ↦
    done p (by rw [Nat.sub_zero, rd_done_count35]; exact hp)

  have owL : OrderWords31 mL (lay31OrdSlot n 72) (order33 ctx j (lastView33 ctx) u) := by
    have h := (KL.orders.2 (lastType ctx)).2.1
    rw [lay33Ord_last hσ] at h
    exact h

  have bankL : BankRows35 ctx L mL (bank74 j') (prevOrder33 ctx u j')
      (fun p v ↦ clipRow74 ctx L j' p .previousFull v) := by
    intro p hp
    obtain ⟨ok, hptr, lst⟩ := done' p hp
    have hcells : ∀ q ∈ donePieces35 ctx L p, pieceCells36 L q (D q) ≤
        (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
      round74Piece_out_cells_le stL.valid ctx q _ fun v hv ↦
        ⟨((done' q (rd_mem_done35.mp hq).1).1.2.2.2.2 v hv).1,
          ((done' q (rd_mem_done35.mp hq).1).1.2.2.2.2 v hv).2.1⟩
    obtain ⟨fit1, fit2⟩ := bankRows74_entry_fit stL.valid cN ctx (donePieces35 ctx L p)
      (rd_not_mem_done_self35 p) (fun q ↦ pieceCells36 L q (D q)) hcells (o := rdOff36 D p) rfl
      (D p).next fun v hv ↦ ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1⟩
    have bj' : bank74 (j' : ℕ) = bank74 ((j : ℕ) + 1) := by rw [hj']
    rw [bj']
    refine ⟨rdOff36 D p, (D p).next, hptr, fit1, fit2, lst, fun v hv ↦
      ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1, ?_⟩⟩
    rw [hj', prevOrder33_succ_ordC33]
    beta_reduce
    rw [rd_clip_handoff35 stL hp j hv]
    exact (ok.2.2.2.2 v hv).2.2

  refine MemSpec.mono (prev33Handoff_spec u j stL KL.dir owL) ?_
  rintro kH mF ⟨owF, FH, ckH⟩
  have FH31 : FrameOn (round31Writes n) mL mF :=
    FH.mono fun a h ↦ by unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase; omega
  have cacheF := cacheFamilyOK38_frame_low cacheL FH31 fun a h ↦ BeyondImp038Driver.round31_low38 h
  have F31 : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mc mF :=
    (FL.mono fun a h ↦ h.imp_left rdWL36_sub_round31).trans (FH31.mono fun a h ↦ Or.inl h)
  have FC31 : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mv mc :=
    FC.mono fun a h ↦ Or.inl (sparseCache36Writes_facts h).1
  have FA : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mv mF := FC31.trans F31
  have offA : ∀ a, (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (seg n ≤ a ∧ a < 4 * seg n) ∨
      (27 * seg n ≤ a ∧ a < 28 * seg n) → ¬ (round31Writes n a ∨ arenaW38 n a) :=
    fun a h hw ↦ hw.elim (writes31_keep n a (by
      show (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (segBase n 1 ≤ a ∧ a < segBase n 4) ∨
        (segBase n 27 ≤ a ∧ a < segBase n 28)
      omega)).1 (nA a (by omega))
  refine ⟨⟨pc_static stL FH (fun a h ↦ by omega),
    ready36_low hbfs curL.ready FH (fun a h ↦ by omega), ⟨rsV.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same KL.dir (FH.same fun a l u h ↦ by omega) le_rfl le_rfl (by omega),
    curL.draws.of_frame FH (fun a l u h ↦ by omega),
    dr_clean_frame KL.posClean FH (fun a l u ↦ by omega),
    rd_hold FH h208L (by omega) (by omega),
    fun _ ↦ by rw [hj']; exact owF,
    fun _ ↦ rd_bankRows_frame35 bankL FH (fun a l u ↦ by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) (by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) cN⟩, ?_, ?_, ?_⟩
  ·
    have hb := rsV.bits.1
    have := x.isLt
    rw [FA.read (by omega) (offA _ (by omega))]
    exact rsV.bits.2 x
  ·
    show Same 176 178 m mF
    refine (FV.same fun a l u ↦ by
      unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega).trans
      ((FC.same fun a l u h ↦ (sparseCache36Writes_facts h).2.2.1
        ⟨l, by omega, by omega, by omega⟩).trans
      ((FL.same fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).1 ⟨l, u⟩) (nA a (by omega))).trans
        (FH.same fun a l u ↦ by omega)))
  ·
    exact (FV.mono fun a h ↦ Or.inl (views31_round31_38 h)).trans FA
  ·
    refine ⟨D, F, fun p hp ↦ (done' p hp).1, cacheF, touchL, idleL, ?_⟩
    have ckC' := ckC.trans (sparseCache36_cost_le T L u)
    unfold round38MachineCost sparseCache36Cost
    omega

@[expose] public def Rounds38LoopSpecAtI
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 Ready ctx L raw u j0 ans0 m →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a = 0) →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds →
          ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ IdleOff38 ctx L F₀ F ∧
        (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        k + potR38 L ctx.σ F₀ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV cgP T ctx L u j (Ds j) else 0) + cg * (ctx.activeRounds + 1) +
          potR38 L ctx.σ F

@[expose] public def RlInv38I (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgV cgP : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (ans0 : ℕ) (F₀ : CacheFamily38) (m0 : Mem (wordWidth 96 n)) (i : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState36 Ready ctx L raw u jj (answerAfter35 ctx L ans0 d) m) ∧
    answerAfter35 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (fun a ↦ loop31Writes n a ∨ arenaW38 n a) m0 m ∧
    ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
      (∀ jj : Fin ctx.rounds, (jj : ℕ) < d →
        ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u jj p (Ds jj p)) ∧
      CacheFamilyOK38 ctx L F m ∧ IdleOff38 ctx L F₀ F ∧ (∀ t g : ℕ, (F t g).a ≤ d) ∧
      a + potR38 L ctx.σ F₀ ≤ ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < d then
        round38MachineCost cgV cgP T ctx L u jj (Ds jj) else 0) + 16 * d + potR38 L ctx.σ F

set_option maxHeartbeats 400000 in

public theorem rl_step38I
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hD : Round38DriverSpecAtI Ready bfs T Kof drv cgV cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx} {ans0 : ℕ}
    {F₀ : CacheFamily38}
    {m0 : Mem (wordWidth 96 n)} (h32 : 32 ≤ n) (hΔ : ctx.Δ ^ 2 ≤ n) {i : ℕ}
    {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv38I Ready Kof cgV cgP T ctx L raw u ans0 F₀ m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦
      RlInv38I Ready Kof cgV cgP T ctx L raw u ans0 F₀ m0 i m' (a + k + 4) := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, Ds, F, hDs, cache, idle, hcalls, ha⟩ := h
  have hbig := word_big n
  have hr := ctx.activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin ctx.rounds, (jd : ℕ) = d := ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin ctx.rounds, (jd' : ℕ) = jd + 1 := ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  have c176 : ctl74Round = 176 := rfl
  have c178 : ctl74Piece = 178 := rfl
  unfold rlBody
  refine MemSpec.bind (hD hbfs hR ctx L raw u jd jd' (answerAfter35 ctx L ans0 jd) F m h32 hΔ
    (by omega) hjd' h176 hlt S cache hcalls) ?_
  rintro kD mD ⟨S', same, FD, D, F', hD', cacheD, touchD, idleD, ck⟩
  have d176 : Holds mD 176 jd := Holds.of_same h176 same (by omega) (by omega) (by omega)
  have d177 : Holds mD 177 (i + 1) := Holds.of_same h177 same (by omega) (by omega) (by omega)
  refine MemSpec.mono (rlTail_spec (by omega) d176 d177) ?_
  rintro kT mT ⟨t176, t177, FT, ckT⟩
  have e2 : answerAfter35 ctx L ans0 ((jd : ℕ) + 1) =
      max (answerAfter35 ctx L ans0 jd) (roundReadout35 ctx L jd) := by
    rw [answerAfter35]
  refine ⟨(jd : ℕ) + 1, by omega, t177, t176, ?_, ?_, ?_, Function.update Ds jd D, F', ?_,
    cacheFamilyOK38_frame_low cacheD FT fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
    idle.trans idleD, touchD.calls_le hcalls, ?_⟩
  · intro jj hjj
    have e : jj = jd' := Fin.ext (hjj.trans hjd'.symm)
    subst e
    rw [e2]
    exact rl_state_frame35 hR S' FT
  · rw [e2]
    exact rd_ans_lt35 S.static (by omega) jd hlt (selected35 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono fun a h ↦ h.imp_left (rl_sub_drv31 a)).trans
      (FT.mono fun a h ↦ Or.inl (rl_sub_tail31 a h)))
  · intro jj hjj p hp
    by_cases e : jj = jd
    · rw [e, Function.update_self]
      exact hD' p hp
    · rw [Function.update_of_ne e]
      have : (jj : ℕ) ≠ jd := fun h ↦ e (Fin.ext h)
      exact hDs jj (by omega) p hp
  · have upd := rl_sum_update31
      (fun jj ↦ round38MachineCost cgV cgP T ctx L u jj (Function.update Ds jd D jj)) jd
    have same' : ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round38MachineCost cgV cgP T ctx L u jj (Function.update Ds jd D jj) else 0) =
        ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round38MachineCost cgV cgP T ctx L u jj (Ds jj) else 0) := by
      refine Finset.sum_congr rfl fun jj _ ↦ ?_
      by_cases hl : (jj : ℕ) < (jd : ℕ)
      · have ne : jj ≠ jd := fun e ↦ by rw [e] at hl; omega
        rw [ite_eq_left hl, ite_eq_left hl, Function.update_of_ne ne]
      · rw [ite_eq_right hl, ite_eq_right hl]
    have last : Function.update Ds jd D jd = D := Function.update_self jd D Ds
    beta_reduce at upd
    rw [last, same'] at upd
    rw [upd]
    omega

public theorem rounds38OfI_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hD : Round38DriverSpecAtI Ready bfs T Kof drv cgV cgP) (hcg : 16 ≤ cg) :
    Rounds38LoopSpecAtI Ready bfs T Kof (rounds31Of drv) cgV cgP cg := by
  intro hbfs hR n ctx L raw u j0 ans0 F₀ m h32 hj0 hans hΔ2 rs cache h0
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv38I Ready Kof cgV cgP T ctx L raw u ans0 F₀ m ctx.activeRounds mI 0 := by
    have z : ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < 0 then
        round38MachineCost cgV cgP T ctx L u jj ((fun _ _ ↦ Piece36Run.dummy ctx) jj) else 0) =
        0 := Finset.sum_eq_zero fun jj _ ↦ by simp
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono fun a h ↦ Or.inl (rl_sub_tail31 a h),
      fun _ _ ↦ Piece36Run.dummy ctx, F₀, fun jj h ↦ absurd h (by omega),
      cacheFamilyOK38_frame_low cache FI fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
      IdleOff38.refl _ _ _, fun t g ↦ (h0 t g).le, by rw [z]⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc
    (RlInv38I Ready Kof cgV cgP T ctx L raw u ans0 F₀ m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step38I hD hbfs hR h32 hΔ2 h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, Ds, F, hDs, cacheL, idleL, callsL, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  refine ⟨SA.answer, SA.static, FL, Ds, F,
    hDs, cacheL, idleL, callsL, by omega⟩

public theorem round38DriverI_spec {cgP : ℕ} (hcg : 2000 ≤ cgP) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round38DriverSpecAtI (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round38Driver cgV33 cgP :=
  round38DriverOfI_spec (round37Views_meets (by unfold cgV33; omega))
    (piece38I_spec hcg rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74 (bfsSteps74 bs74CB))

public theorem rounds38I_spec {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds38LoopSpecAtI (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds38 cgV33 cgP cg :=
  rounds38OfI_spec (round38DriverI_spec hcg rep Cpos C1pos lin) h16

public theorem nsInit_rounds38I {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)) (hn : 32 ≤ n)
    (hj : (j0 : ℕ) = 0) (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m) :
    MemSpec (.seq nsInitAll38 rounds38) m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
          Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ IdleOff38 ctx L CacheFamily38.init F ∧
        (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        k ≤ nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
          cg * (ctx.activeRounds + 1) + potR38 L ctx.σ F := by
  refine MemSpec.bind (nsInitAll38_spec hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, -, F1, hk1⟩
  refine MemSpec.mono (rounds38I_spec hcg h16 rep Cpos C1pos lin bfs74_seeds bfsReady74_ansFrame
    ctx L raw u j0 ans0 CacheFamily38.init m1 hn hj hans hΔ (roundState36_nsInit38 hn hj rs F1)
    ok fun _ _ ↦ rfl) ?_
  rintro k2 m2 ⟨hans2, st2, F2, Ds, F, hDs, ok2, idle2, calls2, hk2⟩
  rw [potR38_init] at hk2
  exact ⟨hans2, st2, (F1.mono fun a h ↦ Or.inl h).trans (F2.mono fun a h ↦ Or.inr h), Ds, F,
    hDs, ok2, idle2, calls2, by omega⟩

end DriverLvl

section Final

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw BeyondImp033Piece
  BeyondImp033Views BeyondImp033Charge BeyondImp033Classify BeyondImp033Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035DriverRd BeyondImp035Spec
  BeyondImp035Flags BeyondImp035Driver31 BeyondImp035Driver
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Call BeyondImp036Type
  BeyondImp036RoundType BeyondImp036Piece BeyondImp036Sparse BeyondImp036Driver
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger BeyondImp037ConvCharge BeyondImp037Batch
  BeyondImp037Sparse BeyondImp037RoundType BeyondImp037Piece BeyondImp037Driver
  BeyondImp038Arena BeyondImp038NsLayout BeyondImp038DenseCallSpec BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Piece BeyondImp038NsInit BeyondImp038Driver
  BeyondImp038PersistentOr BeyondImp038PotentialBridge BeyondImp038CostSum

variable {n : ℕ}

public theorem idle_nonDense38 {ctx : Section74Context n} {L : StaticData74 n}
    {F : CacheFamily38} (idle : IdleOff38 ctx L CacheFamily38.init F) : NonDenseIdle38 ctx L F := by
  intro t g hd
  rw [idle t g fun ⟨_, _, _, h, _⟩ ↦ hd h]
  rfl

public theorem potR38_le_famPot38 {ctx : Section74Context n} {L : StaticData74 n} {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') {F : CacheFamily38}
    (idle : IdleOff38 ctx L CacheFamily38.init F) :
    potR38 L ctx.σ F ≤ potCoef38 62640 1 n * famPot38 ctx L F := by
  have zero : ∀ p : Fin L.count, p ∉ selected35 ctx L → ∀ (t : ℕ) (g : Fin L.G),
      g ∈ q5PieceGroups L p → nsPot38 L p g (F t g).st = 0 := by
    intro p hp t g hg
    have hn : ¬ Act38 ctx L g := by
      rintro ⟨q, hq, -, -, l, u⟩
      have hgp : L.pieceGrpStart p ≤ (g : ℕ) ∧ (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p := by
        simpa [q5PieceGroups] using hg
      exact hp ((ownedDisj38 hv hgp ⟨l, u⟩) ▸ hq)
    rw [idle t g hn]
    simp [nsPot38, CacheFamily38.init, realEntries38_empty]
  rw [famPot38_mul]
  unfold potR38 potP38
  calc ∑ p : Fin L.count, ∑ t ∈ range ctx.σ, pot38 L p t F
      = ∑ p ∈ selected35 ctx L, ∑ t ∈ range ctx.σ, pot38 L p t F := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
        refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun g hg ↦ ?_
        rw [zero p hp t g hg, mul_zero]
    _ = ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, pot38 L p t F := by
        rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (fun t ↦ ∑ p ∈ selected35 ctx L, pot38 L p t F)]
    _ ≤ _ := le_rfl

public theorem potR38_final_le {ctx : Section74Context n} {L : StaticData74 n} {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') (hΔ : 1 ≤ ctx.Δ) (hn8 : n ≤ ctx.Δ ^ 8) {F : CacheFamily38}
    {m : Mem (wordWidth 96 n)} (ok : CacheFamilyOK38 ctx L F m)
    (idle : IdleOff38 ctx L CacheFamily38.init F) :
    potR38 L ctx.σ F ≤ potCoef38 62640 1 n * BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ :=
  (potR38_le_famPot38 hv idle).trans (Nat.mul_le_mul_left _
    (famPot38_le_potMax38 ctx L hv hΔ hn8 F ok.ghost (idle_nonDense38 idle)))

public theorem nsInit_rounds38_total {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)) (hn : 32 ≤ n)
    (hj : (j0 : ℕ) = 0) (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hΔ1 : 1 ≤ ctx.Δ) (hn8 : n ≤ ctx.Δ ^ 8)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m) :
    MemSpec (.seq nsInitAll38 rounds38) m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx,
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
          Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (Ds j p)) ∧
        k ≤ nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
          cg * (ctx.activeRounds + 1) +
          potCoef38 62640 1 n * BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ := by
  refine MemSpec.mono (nsInit_rounds38I hcg h16 rep Cpos C1pos lin ctx L raw u j0 ans0 m hn hj
    hans hΔ rs) ?_
  rintro k m' ⟨ha, st, fr, Ds, F, hDs, ok, idle, -, hk⟩
  have hp := potR38_final_le st.valid hΔ1 hn8 ok idle
  exact ⟨ha, st, fr, Ds, hDs, by omega⟩

end Final

end BeyondImp038Idle

#print axioms BeyondImp038Idle.body38I_spec
#print axioms BeyondImp038Idle.hLoop38UI_spec
#print axioms BeyondImp038Idle.round38TypeI_spec
#print axioms BeyondImp038Idle.round38Type_meetsI
#print axioms BeyondImp038Idle.round38PieceOfI_spec
#print axioms BeyondImp038Idle.piece38I_spec
#print axioms BeyondImp038Idle.round38DriverOfI_spec
#print axioms BeyondImp038Idle.rounds38OfI_spec
#print axioms BeyondImp038Idle.rounds38I_spec
#print axioms BeyondImp038Idle.nsInit_rounds38I
#print axioms BeyondImp038Idle.potR38_le_famPot38
#print axioms BeyondImp038Idle.potR38_final_le
#print axioms BeyondImp038Idle.nsInit_rounds38_total
