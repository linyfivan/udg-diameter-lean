module

public import BeyondImp037BatchAudit
public import BeyondImp036SparseAudit
public import BeyondImp036AccAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Sparse

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp036Sparse BeyondImp036Acc BeyondImp037Views BeyondImp037Call BeyondImp037Batch

variable {n : ℕ}

@[expose] public def sparseCache37 (bfs : Stmt) : Stmt := sparseCache36 bfs

public theorem sparseCache37_prog (bfs : Stmt) :
    sparseCache37 bfs = sparseCache36 bfs ∧
      sparseCache36 bfs = .seq sparseFilter36 (sc36Builds bfs 35) :=
  ⟨rfl, rfl⟩

public theorem sparseReady37_build
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (rd : Ready n ctx m)
    (K : Keep37 ctx L u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (t : Fin ctx.σ)
    (ht : 0 < (t : ℕ)) (hK : (sparseSample36 L ctx.Δ u ++ padS j u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) _ (sparseW36 ctx L padS u j) m)
    {cB cK : ℕ} (hcB : 176 ≤ cB ∧ cB < 256) (hcK : 176 ≤ cK ∧ cK < 256)
    (cb : Holds m cB (lay36Sample n))
    (ck : Holds m cK (sparseSample36 L ctx.Δ u ++ padS j u).length) :
    MemSpec (ord36Call bfs (symPar33 (.auxiliary t)) (sparseSlot36 ((t : ℕ) + 1)) cB cK) m
      fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t : ℕ) + 1)))
        (sparseOrd36 ctx L ctx.Δ t j u (padS j u)) ∧
      Ready n ctx m' ∧ Keep37 ctx L u j m' ∧ DrawsAt33 ctx u m' ∧
      (∀ t' : Fin ctx.σ, 0 < (t' : ℕ) → t' ≠ t →
        OrderWords31 m (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u (padS j u)) →
        OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u (padS j u))) ∧
      FrameOn (build33Writes n (sparseSlot36 ((t : ℕ) + 1))) m m' ∧
      c ≤ ordCost33 T n (sparseSample36 L ctx.Δ u ++ padS j u).length + 320 := by
  have σ36 := K.static.sigma_eq
  have htl := t.isLt
  obtain ⟨h74, h108, hg, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega)
    (by omega)
  have hk : sparseSlot36 ((t : ℕ) + 1) ≤ 180 := by omega
  refine MemSpec.mono (ord36Call_spec hbfs K.static K.dir rd jc (.auxiliary t) rfl hk _ sample
    (lay36Sample_off hK hk) hd hcB hcK cb ck) ?_
  rintro c m' ⟨ow, st', rd', -, F, hc⟩
  refine ⟨ow, rd', keep37_build hk hg K F st', draws_keep_build hk F dw,
    fun t' ht' hne h ↦ ?_, F, hc⟩
  have := t'.isLt
  obtain ⟨-, h108', -⟩ := sparseSlot36_facts (n := n) (τ := (t' : ℕ) + 1) (by omega) (by omega)
  refine orderWords_keep_build hk (by omega) (fun e ↦ hne ?_) F h
  apply Fin.ext
  unfold sparseSlot36 at e
  omega

public theorem sf37_keep {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep37 ctx L u j m) (dw : DrawsAt33 ctx u m)
    (F : FrameOn (sf36Writes n) m m') :
    Ready n ctx m' ∧ Keep37 ctx L u j m' ∧ DrawsAt33 ctx u m' := by
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  have top := repIdTop31 n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have eL := (static74_bases n).2.2.2.2
  have fa := fun a (h : sf36Writes n a) ↦ sf36Writes_facts h
  have st' : Static74 m' ctx L := go31_static_of_frame K.static (F.mono fun a h ↦ (fa a h).2.2)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ sf36Writes n a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := fa a w
    omega
  refine ⟨ready_of_frame36 hbfs rd F fun a h ↦ sf36Writes_sub n a h,
    keep37_of_off K F st' (fun a l u w ↦ by have := fa a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := fa a w; omega)
      (fun a l u w ↦ by have := fa a w; unfold lay36Sample at this; omega),
    dw.of_frame F fun a l u w ↦ by have := fa a w; omega⟩

public theorem cur37_sf36_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn (sf36Writes n) m m') :
    Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  obtain ⟨rd', K', dw'⟩ := sf37_keep hbfs c.ready c.keep c.draws F
  refine ⟨rd', K', fun t ht ↦ ?_, dw'⟩
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  refine orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u w ↦ ?_
  obtain ⟨e, b⟩ := slot33_bounds n (show sparseSlot36 ((t : ℕ) + 1) ≤ 180 by omega)
  have := sf36Writes_facts w
  omega

public theorem sc37Builds_step
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {m₁ : Mem (wordWidth 96 n)}
    (σ36 : ctx.σ = 36) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hK : (sparseSample36 L ctx.Δ u).length ≤ n) (s : ℕ) (hs : s + 1 ≤ 35)
    (rd₁ : Ready n ctx m₁) (K₁ : Keep37 ctx L u j m₁) (dw₁ : DrawsAt33 ctx u m₁)
    (sm₁ : SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
      (sparseSample36 L ctx.Δ u).get m₁)
    (jc₁ : Holds m₁ 176 (j : ℕ)) (cb₁ : Holds m₁ 189 (lay36Sample n))
    (ck₁ : Holds m₁ 190 (sparseSample36 L ctx.Δ u).length) :
    MemSpec (ord36Call bfs (parH33 (s + 1)) (sparseSlot36 (s + 2)) 189 190) m₁ fun c m₂ ↦
      OrderWords31 m₂ (lay31OrdSlot n (sparseSlot36 (s + 1 + 1)))
        (sparseOrd36 ctx L ctx.Δ ⟨s + 1, by omega⟩ j u []) ∧
      Ready n ctx m₂ ∧ Keep37 ctx L u j m₂ ∧ DrawsAt33 ctx u m₂ ∧
      (∀ t' : Fin ctx.σ, 0 < (t' : ℕ) → t' ≠ ⟨s + 1, by omega⟩ →
        OrderWords31 m₁ (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u []) →
        OrderWords31 m₂ (lay31OrdSlot n (sparseSlot36 ((t' : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t' j u [])) ∧
      FrameOn (build33Writes n (sparseSlot36 (s + 1 + 1))) m₁ m₂ ∧
      c ≤ ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320 := by
  have hs1 : s + 1 < ctx.σ := by omega
  have sp₁ : SampleAt36 n (lay36Sample n)
      (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) →
        List (Fin n)) (j : ℕ) u).length
      (sparseW36 ctx L (fun _ _ ↦ []) u j) m₁ :=
    SampleAt36.congr_list (List.append_nil _).symm sm₁
  have ck₁' : Holds m₁ 190 (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) :
      ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (j : ℕ) u).length := by
    rw [List.append_nil]; exact ck₁
  have step := sparseReady37_build (padS := fun _ _ ↦ []) hbfs rd₁ K₁ dw₁ jc₁ hd ⟨s + 1, hs1⟩
    (by simp) (by rw [List.append_nil]; exact hK) sp₁ (cB := 189) (cK := 190)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ cb₁ ck₁'
  have hlen : (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) :
      ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (j : ℕ) u).length =
      (sparseSample36 L ctx.Δ u).length := by simp
  refine MemSpec.mono step ?_
  rintro c₂ m₂ ⟨ow, rd₂, K₂, dw₂, keep, F₂, hc₂⟩
  rw [hlen] at hc₂
  exact ⟨ow, rd₂, K₂, dw₂, keep, F₂, hc₂⟩

public theorem sc37Builds_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep37 ctx L u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hK : (sparseSample36 L ctx.Δ u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
      (sparseSample36 L ctx.Δ u).get m)
    (cb : Holds m 189 (lay36Sample n)) (ck : Holds m 190 (sparseSample36 L ctx.Δ u).length)
    (s : ℕ) (hs : s ≤ 35) :
    MemSpec (sc36Builds bfs s) m fun c m' ↦
      (∀ t : Fin ctx.σ, 0 < (t : ℕ) → (t : ℕ) ≤ s →
        OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t j u [])) ∧
      Ready n ctx m' ∧ Keep37 ctx L u j m' ∧ DrawsAt33 ctx u m' ∧
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      (∀ a x, 176 ≤ a → a < 256 → Holds m a x → Holds m' a x) ∧
      FrameOn (cache36Writes n) m m' ∧
      c ≤ s * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) + 1 := by
  have σ36 := K.static.sigma_eq
  induction s with
  | zero =>
    refine MemSpec.mono (skipStmt_spec m) ?_
    rintro c m' ⟨rfl, rfl⟩
    exact ⟨fun t h1 h2 ↦ absurd h2 (by omega), rd, K, dw, sample, fun a x _ _ h ↦ h,
      FrameOn.refl _ _, by omega⟩
  | succ s ih =>
    refine MemSpec.bind (ih (by omega)) ?_
    rintro c₁ m₁ ⟨ow₁, rd₁, K₁, dw₁, sm₁, cl₁, F₁, hc₁⟩
    have hs1 : s + 1 < ctx.σ := by omega
    refine MemSpec.mono (sc37Builds_step hbfs σ36 hd hK s hs rd₁ K₁ dw₁ sm₁
      (cl₁ _ _ (by norm_num) (by norm_num) jc) (cl₁ _ _ (by norm_num) (by norm_num) cb)
      (cl₁ _ _ (by norm_num) (by norm_num) ck)) ?_
    rintro c₂ m₂ ⟨ow, rd₂, K₂, dw₂, keep, F₂, hc₂⟩
    have hk : sparseSlot36 (s + 1 + 1) ≤ 180 := by unfold sparseSlot36; omega
    refine ⟨fun t h1 h2 ↦ ?_, rd₂, K₂, dw₂,
      sm₁.of_frame F₂ (lay36Sample_off hK hk),
      fun a x l u h ↦ cell_keep_build hk F₂ l u (cl₁ a x l u h),
      F₁.trans (F₂.mono fun a h ↦ ⟨sparseSlot36 (s + 1 + 1), by unfold sparseSlot36; omega,
        by unfold sparseSlot36; omega, h⟩), ?_⟩
    · by_cases ht : (t : ℕ) = s + 1
      · have e : t = ⟨s + 1, hs1⟩ := Fin.ext ht
        subst e
        exact ow
      · exact keep t h1 (fun e ↦ ht (by rw [e])) (ow₁ t h1 (by omega))
    · have e : (s + 1) * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) =
          s * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) +
          (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) := by ring
      omega

public theorem sparseCache37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep37 ctx L u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (h32 : 32 ≤ n) :
    MemSpec (sparseCache36 bfs) m fun c m' ↦
      Cur37 Ready ctx L (fun _ _ ↦ []) u j m' ∧
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      Holds m' 189 (lay36Sample n) ∧ Holds m' 190 (sparseSample36 L ctx.Δ u).length ∧
      (∀ a x, 176 ≤ a → a < 256 → a ≠ 189 → a ≠ 190 → Holds m a x → Holds m' a x) ∧
      FrameOn (sparseCache36Writes n) m m' ∧
      Same (lay31RoundFrame n) (lay31RoundFrame n + 64) m m' ∧
      c ≤ 112 * ctx.Δ ^ 2 + 111 +
        35 * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) := by
  have σ36 := K.static.sigma_eq
  unfold sparseCache36
  refine MemSpec.bind (sparseFilter36_spec K.static K.dir dw hΔ) ?_
  rintro k₁ m₁ ⟨sm₁, cb₁, ck₁, F₁, hk₁⟩
  obtain ⟨rd₁, K₁, dw₁⟩ := sf37_keep hbfs rd K dw F₁
  have ks := (sf36_keeps (ctx := ctx) (L := L) F₁).2.2.2
  refine MemSpec.mono (sc37Builds_spec hbfs rd₁ K₁ dw₁
    (ks _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) jc) hd
    ((sparseSample36_length_le _ _ _).trans hΔ) sm₁ cb₁ ck₁ 35 le_rfl) ?_
  rintro k₂ m₂ ⟨ow, rd₂, K₂, dw₂, sm₂, cl₂, F₂, hk₂⟩
  have F : FrameOn (sparseCache36Writes n) m m₂ :=
    (F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr h)
  refine ⟨⟨rd₂, K₂, fun t ht ↦ ow t ht (by have := t.isLt; omega), dw₂⟩, sm₂,
    cl₂ _ _ (by norm_num) (by norm_num) cb₁, cl₂ _ _ (by norm_num) (by norm_num) ck₁,
    fun a x l u h1 h2 h ↦ cl₂ a x l u (ks a x l u h1 h2 h), F,
    F.same fun i l u w ↦ (sparseCache36Writes_facts w).2.1 h32 ⟨l, u⟩, by omega⟩

public theorem sparseCache37_spec'
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep37 ctx L u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (h32 : 32 ≤ n) :
    MemSpec (sparseCache37 bfs) m fun c m' ↦
      Cur37 Ready ctx L (fun _ _ ↦ []) u j m' ∧
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      Holds m' 189 (lay36Sample n) ∧ Holds m' 190 (sparseSample36 L ctx.Δ u).length ∧
      (∀ a x, 176 ≤ a → a < 256 → a ≠ 189 → a ≠ 190 → Holds m a x → Holds m' a x) ∧
      FrameOn (sparseCache36Writes n) m m' ∧
      Same (lay31RoundFrame n) (lay31RoundFrame n + 64) m m' ∧
      c ≤ 112 * ctx.Δ ^ 2 + 111 +
        35 * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) :=
  sparseCache37_spec hbfs rd K dw jc hd hΔ h32

public theorem cur37_acc_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn (acc36W n) m m') :
    Cur37 Ready ctx L padS u j m' := by
  obtain ⟨e8, e9, -, quad, low, fit, -⟩ := acc36_lay n
  have eP : lay31Pos n = 32 * seg n := rfl
  refine cur37_type33_frame hbfs c (F.mono fun a h ↦ acc36W_type33 n a h)
    (pc_static c.keep.static F fun a h ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at h; omega)
    fun q hq ↦ ?_
  rw [F.read (by omega) (by unfold acc36W acc36W9 acc36W8 acc36Low; omega)]
  exact c.keep.posClean q hq

end BeyondImp037Sparse

#print axioms BeyondImp037Sparse.sparseCache37_prog
#print axioms BeyondImp037Sparse.sparseReady37_build
#print axioms BeyondImp037Sparse.sf37_keep
#print axioms BeyondImp037Sparse.cur37_sf36_frame
#print axioms BeyondImp037Sparse.sc37Builds_step
#print axioms BeyondImp037Sparse.sc37Builds_spec
#print axioms BeyondImp037Sparse.sparseCache37_spec
#print axioms BeyondImp037Sparse.sparseCache37_spec'
#print axioms BeyondImp037Sparse.cur37_acc_frame
