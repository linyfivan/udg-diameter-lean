module

public import BeyondBaseNPMergeSafeAudit
public import Cache74OwnAudit
import all Cache74FoldAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPOwnEnv

open UDG.Ram BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaselineAudit Set

section Pure

variable {S : Set (ℝ × ℝ)} {E : Set ℝ} {R : ℝ}

public theorem pairMergeEnvelopes_good (wantMin : Bool) (lo : ℝ) :
    ∀ F : List (List (ℝ × (ℝ × ℝ))), (∀ A ∈ F, GoodPieces S E R A) →
      ∀ A ∈ pairMergeEnvelopes wantMin R lo F, GoodPieces S E R A
  | [], h => h
  | [_], h => h
  | a :: b :: rest, h => by
    intro A mem
    simp only [pairMergeEnvelopes, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact cbPairMerge_good (h a (by simp)) (h b (by simp))
    · exact pairMergeEnvelopes_good wantMin lo rest (fun x hx ↦ h x (by simp [hx])) A mem

@[expose] public noncomputable def ownLeaves (hi : ℝ) (centers : List (ℝ × ℝ)) :
    List (List (ℝ × (ℝ × ℝ))) :=
  (padCenters centers).map fun p ↦ [(hi, p)]

@[expose] public noncomputable def ownRound (wantMin : Bool) (R lo hi : ℝ) (centers : List (ℝ × ℝ))
    (r : ℕ) : List (List (ℝ × (ℝ × ℝ))) :=
  (pairMergeEnvelopes wantMin R lo)^[r] (ownLeaves hi centers)

public theorem padCenters_mem {centers : List (ℝ × ℝ)} (nonempty : centers ≠ []) {p : ℝ × ℝ}
    (hp : p ∈ padCenters centers) : p ∈ centers := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp only [padCenters, List.headD_cons, List.mem_append, List.mem_replicate] at hp
  rcases hp with h | ⟨_, rfl⟩
  · exact h
  · exact List.mem_cons_self

public theorem ownLeaves_good (hi : ℝ) {centers : List (ℝ × ℝ)} (nonempty : centers ≠ [])
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    ∀ A ∈ ownLeaves hi centers, GoodPieces S E R A := by
  intro A mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact ⟨hc p (padCenters_mem nonempty hp), mem_cuts_of_mem hhi⟩

public theorem ownRound_good (wantMin : Bool) (lo hi : ℝ) {centers : List (ℝ × ℝ)}
    (nonempty : centers ≠ []) (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    ∀ r, ∀ A ∈ ownRound wantMin R lo hi centers r, GoodPieces S E R A
  | 0 => ownLeaves_good hi nonempty hc hhi
  | r + 1 => by
    intro A mem
    simp only [ownRound, Function.iterate_succ_apply'] at mem
    exact pairMergeEnvelopes_good wantMin lo _ (ownRound_good wantMin lo hi nonempty hc hhi r) A mem

end Pure

section PairStep

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem pairStep_gen {W Q scrCap : ℕ} {P : PairState} {wantMin : Bool}
    {lo R top : ℝ} {f g : ℝ → ℝ} {left right : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    (workBelow : W + 17 ≤ Q) (lenAbove : Q + 12 ≤ P.lenPtr) (lenBelow : P.lenPtr + 2 ≤ P.scrE)
    (leftAbove : Q + 12 ≤ P.pL) (centersAbove : Q + 12 ≤ P.qL)
    (endsBelow : P.pL + 2 * P.s ≤ P.scrE) (centersBelow : P.qL + 4 * P.s ≤ P.scrE)
    (scratchOrdered : P.scrE + scrCap ≤ P.scrC) (scratchFits : P.scrC + 2 * scrCap < 2 ^ w)
    (leftFit : left.length ≤ P.s) (rightFit : right.length ≤ P.s)
    (scrRoom : 2 * (left.length + right.length) ≤ scrCap)
    (leftValid : arcEndListValid (representsLowerHeight R f) lo top left)
    (rightValid : arcEndListValid (representsLowerHeight R g) lo top right)
    (cells : PairCells σ.memory Q P lo R)
    (leftLen : σ.memory (BitVec.ofNat w P.lenPtr) = some (.word (BitVec.ofNat w left.length)))
    (rightLen : σ.memory (BitVec.ofNat w (P.lenPtr + 1)) =
      some (.word (BitVec.ofNat w right.length)))
    (leftWords : ArcRecordWords σ.memory P.pL P.qL left)
    (rightWords : ArcRecordWords σ.memory (P.pL + P.s) (P.qL + 2 * P.s) right)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodLeft : GoodPieces S E R left) (goodRight : GoodPieces S E R right) :
    GeneratesAt (Adm L (mergeDepth d e)) (pairStep wantMin W Q) σ := by
  unfold pairStep
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨s1, e1, c0, c2, c3, c4, c5, c6, c7, c8, c9, c10, keep1⟩ := pairPrepare_exec (σ := σ)
    (tape := tape) (cursor := c) (W := W) (Q := Q) (nL := left.length) (nR := right.length)
    (by omega) (by omega) (by omega) (by omega) cells leftLen rightLen
  obtain rfl := exec_det run₁ e1
  have lw1 : ArcRecordWords σ₁.memory P.pL P.qL left :=
    ArcRecordWords.congr (fun a ha ↦ keep1 a (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) leftWords
  have rw1 : ArcRecordWords σ₁.memory (P.pL + P.s) (P.qL + 2 * P.s) right :=
    ArcRecordWords.congr (fun a ha ↦ keep1 a (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) rightWords
  have space : EnvelopeScanSpace w
      ⟨W, P.pL, P.qL, P.pL + P.s, P.qL + 2 * P.s, P.scrE, P.scrC, P.s, P.s, scrCap⟩ := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  have scan := scanEnvelopeProgram_gen (wantMin := wantMin)
    (Lay := ⟨W, P.pL, P.qL, P.pL + P.s, P.qL + 2 * P.s, P.scrE, P.scrC, P.s, P.s, scrCap⟩)
    (top := top) (f := f) (g := g) space leftFit rightFit scrRoom leftValid rightValid c0 c2 c3 c4
    c5 c6 c7 c8 c9 c10 lw1 rw1 hS hR hE two four hlo goodLeft goodRight
  exact GeneratesAt.seq scan fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

end PairStep

section Round

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

@[expose] public def RoundInv (S : Set (ℝ × ℝ)) (E : Set ℝ) (W Q scrCap : ℕ) (wantMin : Bool)
    (R lo top : ℝ) (τ : Store w) : Prop :=
  ∃ (m : ℕ) (envs : List (List (ℝ × (ℝ × ℝ)))) (P : PairState),
    envs.length = 2 * m ∧ P.pairs = m ∧ RoundLayout w W Q scrCap P m ∧
    PairCells τ.memory Q P lo R ∧ BlockArray τ.memory P.pL P.qL P.lenPtr P.s envs ∧
    (∀ x ∈ envs, x.length ≤ P.s ∧
      ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x) ∧
    (∀ x ∈ pairMergeEnvelopes wantMin R lo envs, x.length ≤ 2 * P.s) ∧
    (∀ x ∈ envs, GoodPieces S E R x) ∧
    τ.reg 6 = some (.word (BitVec.ofNat w m))

public theorem roundBody_gt {W Q scrCap : ℕ} {wantMin : Bool} {lo R top : ℝ}
    (positive : lo < top)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (τ : Store w) (v : BitVec w) (inv : RoundInv S E W Q scrCap wantMin R lo top τ)
    (test : τ.reg 6 = some (.word v)) (nz : v ≠ 0) :
    GT (Adm L (mergeDepth d e)) (roundBody wantMin W Q) τ (RoundInv S E W Q scrCap wantMin R lo top) := by
  obtain ⟨m, envs, P, len, pairsEq, layout, cells, blocks, good, caps, goodE, r6⟩ := inv
  rw [r6] at test
  simp only [Option.some.injEq, Value.word.injEq] at test
  subst test
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => exact (nz rfl).elim
    | succ n => exact ⟨n, rfl⟩
  obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, envs = a :: b :: rest := by
    match envs, len with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    | [], h => simp at h
    | [_], h => simp at h; omega
  obtain ⟨aw, al, bw, bl, restBlocks⟩ := blocks
  obtain ⟨aSize, f, aValid⟩ := good a (by simp)
  obtain ⟨bSize, g, bValid⟩ := good b (by simp)
  have capA : (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo a b)).length ≤ 2 * P.s :=
    caps _ (by simp [pairMergeEnvelopes])
  have layout0 := layout
  obtain ⟨lw, ll, llo, lin, lc, lsc, lso, loa, loo, lf, lsr⟩ := layout
  have hm : (m + 1) * P.s = m * P.s + P.s := Nat.succ_mul _ _
  simp only [List.length_cons] at len
  have lenRest : rest.length = 2 * m := by omega
  have restMul : rest.length * P.s = 2 * (m * P.s) := by rw [lenRest]; ring
  refine ⟨?_, ?_⟩
  · unfold roundBody
    exact GeneratesAt.seq (pairStep_gen (scrCap := scrCap) (f := f) (g := g) lw ll (by omega)
      (by omega) (by omega) (by omega) (by omega) lso (by omega) aSize bSize (by omega) aValid
      bValid cells al bl aw bw hS hR hE two four hlo (goodE a (by simp)) (goodE b (by simp)))
      fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁
  · intro tape c k τ' c' run
    unfold roundBody at run
    cases run with
    | seqNormal r₁ r₂ =>
    rename_i σ₁ c₁ k₁ k₂
    obtain ⟨k1, s1, run1, words1, len1, cells1, valid1, size1, kept1, cost1⟩ :=
      pairStep_exec (W := W) (Q := Q) (scrCap := scrCap) (cap := 2 * P.s) (P := P)
        (wantMin := wantMin) (lo := lo) (R := R) (top := top) (f := f) (g := g) (left := a)
        (right := b) (σ := τ) (tape := tape) (cursor := c) lw ll (by omega) (by omega) (by omega)
        (by omega) (by omega) lso loa (by omega) (by omega) (by omega) (by omega) (by omega)
        positive aSize bSize (by omega) capA aValid bValid cells al bl aw bw
    obtain rfl := exec_det r₁ run1
    obtain ⟨s2, reload, s2r6, m2, _⟩ := loadRankArcControl_exec (σ := σ₁) (slot := Q + 7)
      (tape := tape) (cursor := c₁) 6 7 (by omega) cells1.pairs
    obtain rfl := exec_det r₂ reload
    have advPairs : P.advance.pairs = m := by simp [PairState.advance, pairsEq]
    have layout' : RoundLayout w W Q scrCap P.advance m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [PairState.advance]) <;> omega
    have pairOut : ∀ x, x < 2 ^ w → (x < P.scrE ∧ P.outLen + 1 ≤ x ∧ Q + 12 ≤ x) →
        τ'.memory (BitVec.ofNat w x) = τ.memory (BitVec.ofNat w x) := by
      intro x xFits h
      rw [m2, kept1 x xFits (by
        simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or,
          not_and_or, not_le, not_lt]
        omega)]
    have pairOutLens : ∀ x, x < 2 ^ w → (Q + 12 ≤ x ∧ x < P.outLen) →
        τ'.memory (BitVec.ofNat w x) = τ.memory (BitVec.ofNat w x) := by
      intro x xFits h
      rw [m2, kept1 x xFits (by
        simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or,
          not_and_or, not_le, not_lt]
        omega)]
    have restBlocks2 : BlockArray τ'.memory P.advance.pL P.advance.qL P.advance.lenPtr
        P.advance.s rest := by
      have e1 : P.advance.pL = P.pL + P.s + P.s := by simp only [PairState.advance]; ring
      have e2 : P.advance.qL = P.qL + 2 * P.s + 2 * P.s := by simp only [PairState.advance]; ring
      have e3 : P.advance.lenPtr = P.lenPtr + 1 + 1 := by simp only [PairState.advance]
      have e4 : P.advance.s = P.s := rfl
      rw [e1, e2, e3, e4]
      refine BlockArray.congr rest _ _ _ _ (fun x hx ↦ (good x (by simp [hx])).1)
        (fun x hx ↦ ?_) restBlocks
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pairOut x (by omega) ⟨by omega, by omega, by omega⟩
      · exact pairOut x (by omega) ⟨by omega, by omega, by omega⟩
      · exact pairOutLens x (by omega) ⟨by omega, by omega⟩
    exact ⟨m, rest, P.advance, lenRest, advPairs, layout', by rw [m2]; exact cells1, restBlocks2,
      fun x hx ↦ good x (by simp [hx]),
      fun x hx ↦ caps x (by simp only [pairMergeEnvelopes, List.mem_cons]; exact Or.inr hx),
      fun x hx ↦ goodE x (by simp [hx]), by rw [s2r6, advPairs]⟩

public theorem roundLoop_gen {W Q scrCap m : ℕ} {wantMin : Bool} {lo R top : ℝ}
    {envs : List (List (ℝ × (ℝ × ℝ)))} {σ : Store w} {P : PairState}
    (positive : lo < top) (len : envs.length = 2 * m) (pairsEq : P.pairs = m)
    (layout : RoundLayout w W Q scrCap P m) (cells : PairCells σ.memory Q P lo R)
    (blocks : BlockArray σ.memory P.pL P.qL P.lenPtr P.s envs)
    (good : ∀ x ∈ envs, x.length ≤ P.s ∧
      ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x)
    (caps : ∀ x ∈ pairMergeEnvelopes wantMin R lo envs, x.length ≤ 2 * P.s)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodE : ∀ x ∈ envs, GoodPieces S E R x) :
    GeneratesAt (Adm L (mergeDepth d e)) (roundLoop wantMin W Q) σ := by
  have fits : Q + 7 < 2 ^ w := by
    have := layout.fits; have := layout.lens; have := layout.lenOut; have := layout.inputs
    have := layout.centers; have := layout.scratch; have := layout.scrOrdered
    have := layout.outAbove; have := layout.outOrdered; omega
  unfold roundLoop
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨s0, e0, r6, m0, _⟩ := loadRankArcControl_exec (σ := σ) (slot := Q + 7) (tape := tape)
    (cursor := c) 6 7 fits cells.pairs
  obtain rfl := exec_det run₁ e0
  exact (GT.loop (fun τ v inv test nz ↦ roundBody_gt positive hS hR hE two four hlo τ v inv test nz)
    ⟨m, envs, P, len, pairsEq, layout, by rw [m0]; exact cells, by rw [m0]; exact blocks, good,
      caps, goodE, by rw [r6, pairsEq]⟩).gen

@[expose] public def RoundsInv (Q D N B base Lbase : ℕ) (lo R : ℝ)
    (F : ℕ → List (List (ℝ × (ℝ × ℝ)))) (τ : Store w) : Prop :=
  ∃ k r, r + k = D ∧
    EnvRoundCells τ.memory Q (base + r * B) (base + N + r * B) (Lbase + r * N) B N
      (2 ^ (D - r) / 2) (2 ^ r) k lo R ∧
    BlockArray τ.memory (base + r * B) (base + N + r * B) (Lbase + r * N) (2 ^ r) (F r) ∧
    τ.reg 6 = some (.word (BitVec.ofNat w k))

set_option maxHeartbeats 1000000 in

public theorem envRoundsBody_gt {W Q D N B base Lbase : ℕ} {wantMin : Bool} {lo R top : ℝ}
    {F : ℕ → List (List (ℝ × (ℝ × ℝ)))}
    (hN : N = 2 ^ D) (hB : B = 9 * N) (positive : lo < top) (work : W + 17 ≤ Q)
    (lensAbove : Q + 19 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (fitsTop : base + D * B + 3 * N < 2 ^ w)
    (rounds : ∀ r, r < D → F (r + 1) = pairMergeEnvelopes wantMin R lo (F r))
    (good : ∀ r ≤ D, (F r).length = 2 ^ (D - r) ∧
      ∀ x ∈ F r, x.length ≤ 2 ^ r ∧
        ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x)
    (goodF : ∀ r ≤ D, ∀ x ∈ F r, GoodPieces S E R x)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (τ : Store w) (v : BitVec w) (inv : RoundsInv Q D N B base Lbase lo R F τ)
    (test : τ.reg 6 = some (.word v)) (nz : v ≠ 0) :
    GT (Adm L (mergeDepth d e)) (envRoundsBody wantMin W Q) τ
      (RoundsInv Q D N B base Lbase lo R F) := by
  obtain ⟨k, r, hr, env, blocks, r6⟩ := inv
  rw [r6] at test
  simp only [Option.some.injEq, Value.word.injEq] at test
  subst test
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => exact (nz rfl).elim
    | succ n => exact ⟨n, rfl⟩
  have rD : r < D := by omega
  obtain ⟨lenR, goodR⟩ := good r rD.le
  obtain ⟨lenR1, goodR1⟩ := good (r + 1) (by omega)
  have hDr : D - r = (D - (r + 1)) + 1 := by omega
  have hm : 2 ^ (D - r) / 2 = 2 ^ (D - (r + 1)) := by rw [hDr, pow_succ]; simp
  have h2m : 2 ^ (D - r) = 2 * (2 ^ (D - r) / 2) := by rw [hm, hDr, pow_succ, mul_comm]
  have mPos : 1 ≤ 2 ^ (D - r) / 2 := by rw [hm]; exact Nat.one_le_two_pow
  have hms : 2 * (2 ^ (D - r) / 2 * 2 ^ r) = N := by
    rw [hm, hN, ← mul_assoc, ← pow_succ', ← pow_add]
    congr 1
    omega
  have hs2 : 2 * 2 ^ r ≤ N := by
    rw [hN, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2mN : 2 * (2 ^ (D - r) / 2) ≤ N := by
    rw [← h2m, hN]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have sPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hrB : (r + 1) * B = r * B + B := Nat.succ_mul _ _
  have hDB : (r + 1) * B ≤ D * B := Nat.mul_le_mul_right _ (by omega)
  have hrN : (r + 1) * N = r * N + N := Nat.succ_mul _ _
  have hrN2 : (r + 2) * N = r * N + 2 * N := by ring
  have hDN : (r + 2) * N ≤ (D + 1) * N := Nat.mul_le_mul_right _ (by omega)
  have hDlt : D < N := by rw [hN]; exact Nat.lt_two_pow_self
  have hLen : (F r).length * 2 ^ r = N := by rw [lenR, h2m, mul_assoc, hms]
  have hLen1 : (F (r + 1)).length * 2 ^ (r + 1) = N := by
    rw [lenR1, ← pow_add, hN]
    congr 1
    omega
  have hlenN : (F r).length ≤ N := by
    rw [← hLen]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hlen1N : (F (r + 1)).length ≤ N := by
    rw [← hLen1]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have layout : RoundLayout w W Q (2 * N)
      ⟨base + r * B, base + N + r * B, Lbase + r * N, base + r * B + B, base + N + r * B + B,
        Lbase + r * N + N, 2 ^ r, 2 ^ (D - r) / 2, base + N + r * B + 2 * N,
        base + N + r * B + 4 * N⟩
      (2 ^ (D - r) / 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  have capsR : ∀ x ∈ pairMergeEnvelopes wantMin R lo (F r), x.length ≤ 2 * 2 ^ r := by
    intro x hx
    rw [← rounds r rD] at hx
    have := (goodR1 x hx).1
    rw [pow_succ] at this
    omega
  refine ⟨?_, ?_⟩
  · unfold envRoundsBody
    refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) τ) fun tape c kk σ₁ c₁ run₁ ↦ ?_
    obtain ⟨s1, e1, cells1, env1, keep1⟩ := roundSetup_exec (σ := τ) (tape := tape) (cursor := c)
      (by omega) env
    obtain rfl := exec_det run₁ e1
    have blocks1 : BlockArray σ₁.memory (base + r * B) (base + N + r * B) (Lbase + r * N) (2 ^ r)
        (F r) :=
      BlockArray.congr _ _ _ _ _ (fun e he ↦ (goodR e he).1) (fun a ha ↦ keep1 a (by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) blocks
    exact GeneratesAt.seq (roundLoop_gen (wantMin := wantMin) (envs := F r)
      (m := 2 ^ (D - r) / 2) positive (lenR.trans h2m) rfl layout cells1 blocks1
      (fun e he ↦ goodR e he) capsR hS hR hE two four hlo (goodF r rD.le))
      fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  · intro tape c kk τ' c' run
    unfold envRoundsBody at run
    cases run with
    | seqNormal r₁ r₂ =>
    rename_i σ₁ c₁ k₁ k₂
    cases r₂ with
    | seqNormal r₂ r₃ =>
    rename_i σ₂ c₂ k₃ k₄
    obtain ⟨s1, e1, cells1, env1, keep1⟩ := roundSetup_exec (σ := τ) (tape := tape) (cursor := c)
      (by omega) env
    obtain rfl := exec_det r₁ e1
    have blocks1 : BlockArray σ₁.memory (base + r * B) (base + N + r * B) (Lbase + r * N) (2 ^ r)
        (F r) :=
      BlockArray.congr _ _ _ _ _ (fun e he ↦ (goodR e he).1) (fun a ha ↦ keep1 a (by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) blocks
    obtain ⟨kr, s2, e2, blocks2, valid2, cells2, kept2, cost2⟩ :=
      roundLoop_exec (tape := tape) (cursor := c₁) (wantMin := wantMin) (envs := F r)
        (m := 2 ^ (D - r) / 2) positive (lenR.trans h2m) rfl layout cells1 blocks1
        (fun e he ↦ goodR e he) capsR
    obtain rfl := exec_det r₂ e2
    rw [← rounds r rD] at blocks2
    have env2 : EnvRoundCells σ₂.memory Q (base + r * B) (base + N + r * B) (Lbase + r * N) B N
        (2 ^ (D - r) / 2) (2 ^ r) (k + 1) lo R := by
      refine EnvRoundCells.congr (fun i hi ↦ ?_) env1
      rcases hi with rfl | hi
      · rw [cells2.stride, PairState.advance_iterate_s, env1.stride]
      · rw [kept2 _ (by omega) (by
          simp only [roundWrites, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt]
          omega)]
    obtain ⟨s3, e3, env3, r6', keep3⟩ := roundNext_exec (tape := tape) (cursor := c₂)
      (by omega) (by omega) (by omega) env2
    obtain rfl := exec_det r₃ e3
    have eE : base + r * B + B = base + (r + 1) * B := by omega
    have eC : base + N + r * B + B = base + N + (r + 1) * B := by omega
    have eL : Lbase + r * N + N = Lbase + (r + 1) * N := by omega
    have eM : 2 ^ (D - r) / 2 / 2 = 2 ^ (D - (r + 1)) / 2 := by rw [hm]
    have eS : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
    rw [eE, eC, eL, eM, eS, show k + 1 - 1 = k by omega] at env3
    rw [show k + 1 - 1 = k by omega] at r6'
    have blocks3 : BlockArray τ'.memory (base + (r + 1) * B) (base + N + (r + 1) * B)
        (Lbase + (r + 1) * N) (2 ^ (r + 1)) (F (r + 1)) := by
      have e2s : (2 * 2 ^ r) = 2 ^ (r + 1) := by rw [pow_succ]; ring
      dsimp only at blocks2
      rw [eE, eC, eL, e2s] at blocks2
      refine BlockArray.congr _ _ _ _ _ (fun e he ↦ (goodR1 e he).1) (fun a ha ↦ keep3 a
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) blocks2
    exact ⟨k, r + 1, by omega, env3, blocks3, r6'⟩

public theorem envRoundsProgram_gen {W Q base Lbase D N : ℕ} {wantMin : Bool} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1) ^ 2)
    (work : W + 17 ≤ Q) (lensAbove : Q + 19 ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (fitsTop : base + D * (9 * N) + 3 * N < 2 ^ w)
    (cells : EnvRoundCells σ.memory Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R)
    (leaves : BlockArray σ.memory base (base + N) Lbase 1 (ownLeaves hi centers))
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (envRoundsProgram wantMin W Q) σ := by
  subst hD hN
  have rounds : ∀ r, r < Nat.clog 2 centers.length → ownRound wantMin R lo hi centers (r + 1) =
      pairMergeEnvelopes wantMin R lo (ownRound wantMin R lo hi centers r) :=
    fun r _ ↦ Function.iterate_succ_apply' _ _ _
  have good : ∀ r ≤ Nat.clog 2 centers.length,
      (ownRound wantMin R lo hi centers r).length = 2 ^ (Nat.clog 2 centers.length - r) ∧
      ∀ x ∈ ownRound wantMin R lo hi centers r, x.length ≤ 2 ^ r ∧
        ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo hi x :=
    fun r hr ↦ paddedRound_envelopes wantMin R lo hi centers positive nonempty full r hr
  have fits : Q + 18 < 2 ^ w := by
    have : 0 < 2 ^ Nat.clog 2 centers.length := Nat.two_pow_pos _
    have : Nat.clog 2 centers.length * (9 * 2 ^ Nat.clog 2 centers.length) ≥ 0 := Nat.zero_le _
    omega
  unfold envRoundsProgram
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨s0, e0, r6, m0, _⟩ := loadRankArcControl_exec (σ := σ) (slot := Q + 18) (tape := tape)
    (cursor := c) 6 7 fits cells.rounds
  obtain rfl := exec_det run₁ e0
  exact (GT.loop (fun τ v inv test nz ↦ envRoundsBody_gt (W := W) rfl rfl positive work lensAbove
    lensBelow fitsTop rounds good (fun r _ ↦ ownRound_good wantMin lo hi nonempty hc hhi r)
    hS hR hE two four hlo τ v inv test nz)
    ⟨Nat.clog 2 centers.length, 0, by omega, by rw [m0]; simpa using cells,
      by rw [m0]; simpa [ownRound] using leaves, r6⟩).gen

end Round

section Own

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem envelopeConstruct_gen {W T Q S0 base Lbase D N : ℕ} {wantMin : Bool}
    {lo R hi : ℝ} {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (lensAbove : Q + 19 ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S0)
    (srcFits : S0 + 2 * centers.length + 1 < 2 ^ w)
    (leafCells : LeafCells σ.memory T S0 2 base (base + N) Lbase centers.length hi)
    (srcBase : σ.memory (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S0)))
    (padCell : σ.memory (BitVec.ofNat w (T + 8)) =
      some (.word (BitVec.ofNat w (N - centers.length))))
    (source : SrcCenters σ.memory S0 2 centers)
    (roundCells : EnvRoundCells σ.memory Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (envelopeConstruct wantMin W T Q) σ := by
  have nLe : centers.length ≤ N := by rw [← hN, ← hD]; exact Nat.le_pow_clog (by decide) _
  have padSum : centers.length + (N - centers.length) = N := by omega
  have hLN : N ≤ (D + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
  have hDN : 0 ≤ D * (9 * N) := Nat.zero_le _
  have padEq : padCenters centers =
      centers ++ List.replicate (N - centers.length) (centers.headD (0, 0)) := by
    rw [← hN, ← hD]; rfl
  unfold envelopeConstruct
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₁ c₁ run₁ ↦ ?_
  obtain ⟨k1, s1, run1, leaves, keep1, cost1⟩ :=
    leafInit_exec (tape := tape) (cursor := c) (pad := N - centers.length) nonempty
      (by rw [padSum]; omega) srcFits (by omega) (by rw [padSum]; omega) (by rw [padSum])
      (by rw [padSum]; omega) leafCells srcBase padCell source
  obtain rfl := exec_det run₁ run1
  rw [padSum] at keep1
  have leaves' : BlockArray σ₁.memory base (base + N) Lbase 1 (ownLeaves hi centers) := by
    rw [ownLeaves, padEq]; exact leaves
  have roundCells1 : EnvRoundCells σ₁.memory Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R :=
    EnvRoundCells.congr (fun i hi' ↦ keep1 (Q + i) (by omega) (by omega)) roundCells
  exact envRoundsProgram_gen hD hN positive nonempty full (by omega) lensAbove lensBelow (by omega)
    roundCells1 leaves' hS hR hE two four hlo hc hhi

public theorem ownBuild_gen {W T Q O D N S0 Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (ctrlLow : Q + 19 ≤ O)
    (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S0) (srcBelow : S0 + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells σ.memory O centers.length S0 Lbase base p dE lo R hi)
    (source : SrcCenters σ.memory S0 2 centers)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (ownBuild W T Q O) σ := by
  have cN : centers.length ≤ N := by rw [← hN, ← hD]; exact Nat.le_pow_clog (by decide) _
  have positiveLen : 0 < centers.length := by
    cases centers with
    | nil => exact absurd rfl nonempty
    | cons _ _ => simp
  have width : 1 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold ownBuild
  refine GeneratesAt.seq_spec (by rfl) (ownPrep_spec hD hN leafBelow ctrlLow width positiveLen
    (by omega) (by omega) cells) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨leaf, s7, s8, round, -, -, -, keep1, -⟩ := h₁
  have source1 : SrcCenters σ₁.memory S0 2 centers :=
    SrcCenters.congr_above (lo := S0) (fun x hx hS ↦ keep1.read hx (by omega) (by omega))
      centers S0 2 le_rfl (by omega) source
  exact GeneratesAt.seq (envelopeConstruct_gen (W := W) (wantMin := true) hD hN positive nonempty
    full workBelow leafBelow (by omega) lensBelow srcAbove (by omega) leaf s7 s8 source1 round
    hS hR hE two four hlo hc hhi) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

public theorem ownField_gen {W T Q O D N S0 Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi)
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (ctrlLow : Q + 19 ≤ O)
    (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S0) (srcBelow : S0 + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells σ.memory O centers.length S0 Lbase base p dE lo R hi)
    (source : SrcCenters σ.memory S0 2 centers)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (ownField W T Q O) σ := by
  have hLN : N ≤ (D + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
  unfold ownField
  refine GeneratesAt.ite_cell (by omega) cells.countCell
    (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ) fun nz τ hτ ↦ ?_
  have nonempty : centers ≠ [] := by
    rintro rfl
    exact nz rfl
  rw [← hτ] at cells source
  exact ownBuild_gen hD hN positive nonempty full workBelow leafBelow ctrlLow ctrlBelow lensBelow
    srcAbove srcBelow descBelow fits cells source hS hR hE two four hlo hc hhi

public theorem cacheOwn74_gen {O D N S0 Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi)
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (ctrlLow : 91 ≤ O) (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S0) (srcBelow : S0 + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells σ.memory O centers.length S0 Lbase base p dE lo R hi)
    (source : SrcCenters σ.memory S0 2 centers)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    GeneratesAt (Adm L (mergeDepth d e)) (cacheOwn74 O) σ :=
  ownField_gen (W := 40) (T := 60) (Q := 72) hD hN positive full (by norm_num) (by norm_num)
    ctrlLow ctrlBelow lensBelow srcAbove srcBelow descBelow fits cells source hS hR hE two four hlo
    hc hhi

public theorem cacheOwn74_safe {O D N S0 Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {σ : Store w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi)
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (ctrlLow : 91 ≤ O) (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S0) (srcBelow : S0 + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells σ.memory O centers.length S0 Lbase base p dE lo R hi)
    (source : SrcCenters σ.memory S0 2 centers)
    (hS : ∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (hc : ∀ p ∈ centers, p ∈ S) (hhi : hi ∈ E) :
    MemSpec (cacheOwn74 O) σ.memory (fun _ m' ↦
      RankArcPackedFieldMemory p dE (dE + arcFieldPieceCount (ownArcFieldList centers R lo hi))
        (ownArcFieldList centers R lo hi) m') ∧
      GeneratesAt (Adm L (mergeDepth d e)) (cacheOwn74 O) σ ∧
      GoodField S E R (ownArcFieldList centers R lo hi) :=
  ⟨MemSpec.mono (cacheOwn74_spec hD hN positive full ctrlLow ctrlBelow lensBelow srcAbove srcBelow
      descBelow fits cells source) fun _ _ h ↦ h.1,
    cacheOwn74_gen hD hN positive full ctrlLow ctrlBelow lensBelow srcAbove srcBelow descBelow fits
      cells source hS hR hE two four hlo hc hhi,
    ownArcFieldList_good centers lo hi hc hhi⟩

end Own

section FoldMax

variable {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)} {E : Set ℝ}

@[expose] public def FoldLoopInv (H W ae ac oc outCap vb n : ℕ) (R lo hi : ℝ)
    (acc : ℕ → Option (List (ℝ × (ℝ × ℝ)))) (m₀ : Mem w) (τ : Store w) : Prop :=
  ∃ i, i ≤ n ∧
    τ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w i)) ∧
    τ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w (vb + (n - i)))) ∧
    FoldAccMemory τ.memory H ae ac R lo hi (acc (n - i)) ∧
    FoldFrame H W ae oc outCap m₀ τ.memory ∧
    τ.reg 6 = some (.word (BitVec.ofNat w i))

public theorem foldLoop_gen {H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {merge : Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) →
      Option (List (ℝ × (ℝ × ℝ)))} {body : Stmt}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {acc : ℕ → Option (List (ℝ × (ℝ × ℝ)))}
    {addr : ℕ → ℕ} {A : Set ℝ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    (bodySpec : FoldBodySpec w body merge H W off ae ac se sc oe oc scrCap outCap R lo hi)
    (bodyGen : ∀ (a f : Option (List (ℝ × (ℝ × ℝ)))) (i p q : ℕ) (τ : Store w),
      FoldControl τ.memory H lo R ae ac se sc oe oc →
      τ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))) →
      τ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)) →
      W + 17 ≤ p → p + 1 ≤ ae →
      τ.memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w q)) →
      FoldChildMemory τ.memory (W + 17) ae (q + off) R lo hi f →
      FoldAccMemory τ.memory H ae ac R lo hi a →
      arcFieldPieceCount a ≤ outCap →
      2 * (arcFieldPieceCount a + arcFieldPieceCount f) ≤ scrCap →
      GoodField S E R a → GoodField S E R f → GeneratesAt A body τ)
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accSucc : ∀ j < fs.length, acc (j + 1) = merge (acc j) (fs.getD j none))
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (acc j) ≤ outCap)
    (scrRoom : ∀ j < fs.length,
      2 * (arcFieldPieceCount (acc j) + arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      σ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory σ.memory (W + 17) ae (addr j + off) R lo hi (fs.getD j none))
    (start : FoldAccMemory σ.memory H ae ac R lo hi (acc 0))
    (goodAcc : ∀ j, GoodField S E R (acc j))
    (goodChild : ∀ j < fs.length, GoodField S E R (fs.getD j none)) :
    GeneratesAt A (whileCell (H + 18) body) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  unfold whileCell
  refine GeneratesAt.seq (GeneratesAt.of_noNew (by rfl) σ) fun tape c k σ₂ c₂ run₂ ↦ ?_
  obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c) 6 7
    (show H + 18 < 2 ^ w by omega) countCell
  obtain rfl := exec_det run₂ e2
  refine GeneratesAt.loop (P := FoldLoopInv H W ae ac oc outCap vb fs.length R lo hi acc σ.memory)
    ?_ ?_ ⟨fs.length, le_rfl, by rw [m2]; exact countCell,
      by rw [m2, Nat.sub_self, Nat.add_zero]; exact baseCell,
      by rw [m2, Nat.sub_self]; exact start, by rw [m2]; exact FoldFrame.refl _, r6⟩
  · rintro τ v ⟨i, hi, hc, hp, ha, hf, hr⟩ test nz
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
      cases i with
      | zero => exact (nz rfl).elim
      | succ n => exact ⟨n, rfl⟩
    have hj : fs.length - (i' + 1) < fs.length := by omega
    exact GeneratesAt.seq (bodyGen _ _ i' _ _ τ (control.frame (by omega) hf) hc hp (by omega)
      (by omega) (by rw [hf.keeps.read (by omega) (by omega) (by omega)]; exact ptrs _ hj)
      ((children _ hj).frame (hf.keeps.same le_rfl (Or.inl le_rfl))) ha (accRoom _ (by omega))
      (scrRoom _ hj) (goodAcc _) (goodChild _ hj))
      fun _ _ _ τ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) τ₁
  · rintro τ v tape c k τ' c' ⟨i, hi, hc, hp, ha, hf, hr⟩ test nz run
    rw [hr] at test
    simp only [Option.some.injEq, Value.word.injEq] at test
    subst test
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
      cases i with
      | zero => exact (nz rfl).elim
      | succ n => exact ⟨n, rfl⟩
    have hj : fs.length - (i' + 1) < fs.length := by omega
    cases run with
    | seqNormal r₁ r₂ =>
      obtain ⟨acc', c18', c19', frame', -⟩ := MemSpec.reached
        (bodySpec _ _ i' _ _ τ.memory (control.frame (by omega) hf) hc hp (by omega) (by omega)
          (by rw [hf.keeps.read (by omega) (by omega) (by omega)]; exact ptrs _ hj)
          ((children _ hj).frame (hf.keeps.same le_rfl (Or.inl le_rfl))) ha
          (accRoom _ (by omega)) (by rw [← accSucc _ hj]; exact accRoom _ (by omega))
          (scrRoom _ hj)) r₁
      rename_i τ₁ c₁ k₁ k₂
      obtain ⟨s3, e3, r6', m3, -⟩ := loadRankArcControl_exec (tape := tape) (cursor := c₁) 6 7
        (show H + 18 < 2 ^ w by omega) c18'
      obtain rfl := exec_det r₂ e3
      refine ⟨i', by omega, by rw [m3]; exact c18', ?_, ?_, by rw [m3]; exact hf.trans frame', r6'⟩
      · rw [m3, show vb + (fs.length - i') = vb + (fs.length - (i' + 1)) + 1 by omega]
        exact c19'
      · rw [m3, show fs.length - i' = fs.length - (i' + 1) + 1 by omega, accSucc _ hj]
        exact acc'

public theorem foldMaxBody_absent_gen {A : Set ℝ}
    {H W off ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    {acc f : Option (List (ℝ × (ℝ × ℝ)))} {i p a : ℕ} {σ : Store w}
    (counter : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))))
    (cursor : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)))
    (pAbove : W + 17 ≤ p) (pBelow : p + 1 ≤ ae)
    (ptr : σ.memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w a)))
    (child : FoldChildMemory σ.memory (W + 17) ae (a + off) R lo hi f)
    (accMem : FoldAccMemory σ.memory H ae ac R lo hi acc)
    (accRoom : arcFieldPieceCount acc ≤ outCap)
    (absent : acc = none ∨ f = none) :
    GeneratesAt A (foldMaxBody H W off) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨dAbove, dBelow, e', c', packed, arrays⟩ := child
  unfold foldMaxBody
  refine GeneratesAt.seq_spec (by rfl) (foldLoadChild_spec (i := i) (by omega) (by omega)
    (by omega) counter cursor ptr packed.descriptorCells) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨d0, d1, d2, c18, c19, s0, s8, keep, -⟩ := h₁
  have accMem1 := accMem.of_load (by omega) accOrdered (by omega) accRoom s8 keep
  cases acc with
  | none =>
    exact GeneratesAt.ite_cell (by omega) (by exact accMem1)
      (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ) fun nz _ _ ↦ (nz rfl).elim
  | some pa =>
    rcases absent with h | rfl
    · cases h
    · exact GeneratesAt.ite_cell (by omega) accMem1.1
        (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ) fun _ τ hτ ↦
          GeneratesAt.ite_cell (by omega) (by rw [hτ]; exact d0)
            (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun nz _ _ ↦ (nz rfl).elim

public theorem foldMaxBody_gen {H W off ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    {acc f : Option (List (ℝ × (ℝ × ℝ)))} {i p a : ℕ} {σ : Store w}
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (counter : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))))
    (cursor : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)))
    (pAbove : W + 17 ≤ p) (pBelow : p + 1 ≤ ae)
    (ptr : σ.memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w a)))
    (child : FoldChildMemory σ.memory (W + 17) ae (a + off) R lo hi f)
    (accMem : FoldAccMemory σ.memory H ae ac R lo hi acc)
    (accRoom : arcFieldPieceCount acc ≤ outCap)
    (scrRoom : 2 * (arcFieldPieceCount acc + arcFieldPieceCount f) ≤ scrCap)
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodAcc : GoodField S E R acc) (goodF : GoodField S E R f) :
    GeneratesAt (Adm L (mergeDepth d e)) (foldMaxBody H W off) σ := by
  cases acc with
  | none =>
    exact foldMaxBody_absent_gen space counter cursor pAbove pBelow ptr child accMem accRoom
      (Or.inl rfl)
  | some pa =>
    cases f with
    | none =>
      exact foldMaxBody_absent_gen space counter cursor pAbove pBelow ptr child accMem accRoom
        (Or.inr rfl)
    | some q =>
      have sp := space
      obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
      obtain ⟨dAbove, dBelow, e', c', packed, arrays⟩ := child
      unfold foldMaxBody
      refine GeneratesAt.seq_spec (by rfl) (foldLoadChild_spec (i := i) (by omega) (by omega)
        (by omega) counter cursor ptr packed.descriptorCells) fun σ₁ k₁ h₁ ↦ ?_
      obtain ⟨d0, d1, d2, c18, c19, s0, s8, keep, -⟩ := h₁
      have frame1 : FoldFrame H W ae oc outCap σ.memory σ₁.memory :=
        foldFrame_of_load order s0 s8 keep
      have control1 := control.frame (by omega) frame1
      have accMem1 := accMem.of_load (by omega) accOrdered (by omega) accRoom s8 keep
      obtain ⟨-, qWords, -, -⟩ := packed.records
      obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
      have qWords1 : ArcRecordWords σ₁.memory e' c' q := ArcRecordWords.congr (fun s hs ↦ by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
        qWords
      rw [foldPc_some, foldPc_some] at scrRoom
      rw [foldPc_some] at accRoom
      refine GeneratesAt.ite_cell (by omega) accMem1.1
        (fun _ τ _ ↦ GeneratesAt.of_noNew (by rfl) τ) fun _ τ hτ ↦ ?_
      refine GeneratesAt.ite_cell (by omega) (by rw [hτ]; exact d0)
        (fun _ τ' _ ↦ GeneratesAt.of_noNew (by rfl) τ') fun _ τ' hτ' ↦ ?_
      exact foldMergeStep_gen (wantMin := false) (hτ'.trans hτ) space eAbove eBelow cAbove cBelow
        accRoom scrRoom control1 accMem1 d0 d1 d2 qWords1 ⟨gq, qValid⟩ hS hR hE two four hlo
        (goodAcc pa rfl) (goodF q rfl)

public theorem foldMaxInit_spec {H W ae ac se sc oe oc scrCap outCap e c : ℕ} {R lo hi : ℝ}
    {first : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (d0 : m (BitVec.ofNat w (H + 5)) =
      some (.word (BitVec.ofNat w (arcFieldPieceCount first))))
    (d1 : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e)))
    (d2 : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c)))
    (room : arcFieldPieceCount first ≤ outCap)
    (arrays : ∀ q, first = some q → W + 17 ≤ e ∧ e + q.length ≤ ae ∧ W + 17 ≤ c ∧
      c + 2 * q.length ≤ ae ∧ ArcRecordWords m e c q ∧
      ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q) :
    MemSpec (iteCell (H + 5) (storeConstCell 0 (H + 20)) (foldCopyChild H)) m fun _ m₂ ↦
      FoldAccMemory m₂ H ae ac R lo hi first ∧ FoldFrame H W ae oc outCap m m₂ ∧
      Same (H + 18) (H + 20) m m₂ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  cases first with
  | none =>
    refine MemSpec.iteCell_zero (by exact d0) ?_ (by omega)
    refine MemSpec.mono (foldSetNone_spec (ae := ae) (ac := ac) (oc := oc) (outCap := outCap)
      (R := R) (lo := lo) (hi := hi) order (by omega)) ?_
    rintro k m' ⟨acc', frame', same', -⟩
    exact ⟨acc', frame', same'⟩
  | some q =>
    obtain ⟨eAbove, eBelow, cAbove, cBelow, qWords, gq, qValid⟩ := arrays q rfl
    have qne : q ≠ [] := by
      rintro rfl
      exact positive.ne qValid
    have qpos : 0 < q.length := List.length_pos_of_ne_nil qne
    rw [foldPc_some] at d0 room
    refine MemSpec.iteCell_nonzero d0 (ofNat_word_ne_zero qpos (by omega)) ?_ (by omega)
    refine MemSpec.mono (foldCopyAcc_spec space eAbove eBelow cAbove cBelow room control d0 d1 d2
      qWords ⟨gq, qValid⟩) ?_
    rintro k m' ⟨acc', frame', same', -⟩
    exact ⟨acc', frame', same'⟩

public theorem foldMaxInit_gen {A : Set ℝ} (H : ℕ) (σ : Store w) :
    GeneratesAt A (iteCell (H + 5) (storeConstCell 0 (H + 20)) (foldCopyChild H)) σ :=
  GeneratesAt.of_noNew (by rfl) σ

public theorem cbFoldMax_gen {H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {addr : ℕ → ℕ} {σ : Store w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (nonempty : fs ≠ [])
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (foldArcChildMax R lo (fs.take j)) ≤ outCap)
    (scrRoom : ∀ j < fs.length, 2 * (arcFieldPieceCount (foldArcChildMax R lo (fs.take j)) +
      arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl σ.memory H lo R ae ac se sc oe oc)
    (countCell : σ.memory (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : σ.memory (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      σ.memory (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory σ.memory (W + 17) ae (addr j + off) R lo hi (fs.getD j none))
    (hS : ∀ x ∈ S, x.1 ∈ Adm L d ∧ x.2 ∈ Adm L d) (hR : R ∈ Adm L d) (hE : E ⊆ Adm L e)
    (two : (2 : ℝ) ∈ Adm L d) (four : (4 : ℝ) ∈ Adm L d) (hlo : lo ∈ Adm L e)
    (goodChildren : ∀ f ∈ fs, GoodField S E R f) :
    GeneratesAt (Adm L (mergeDepth d e)) (cbFoldMax H W off) σ := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨dAbove, dBelow, e', c', packed, arrays⟩ := children 0 (by simp)
  rw [List.getD_cons_zero] at packed arrays
  have ptr0 := ptrs 0 (by simp)
  rw [Nat.add_zero] at ptr0
  have room0 : arcFieldPieceCount first ≤ outCap := accRoom 1 (by simp)
  unfold cbFoldMax
  refine GeneratesAt.seq_spec (by rfl) (foldLoadChild_spec (i := rest.length) (by omega) (by omega)
    (by simp only [List.length_cons] at ptrBelow; omega) countCell baseCell ptr0
    packed.descriptorCells) fun σ₁ k₁ h₁ ↦ ?_
  obtain ⟨d0, d1, d2, c18, c19, s0, s8, keep, -⟩ := h₁
  have frame1 : FoldFrame H W ae oc outCap σ.memory σ₁.memory := foldFrame_of_load order s0 s8 keep
  have control1 := control.frame (by omega) frame1
  have init := foldMaxInit_spec (first := first) (e := e') (c := c') space positive control1 d0 d1
    d2 room0 fun q hq ↦ by
      subst hq
      obtain ⟨-, qWords, -, -⟩ := packed.records
      obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
      exact ⟨eAbove, eBelow, cAbove, cBelow, ArcRecordWords.congr (fun s hs ↦ by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
        qWords, gq, qValid⟩
  refine GeneratesAt.seq_spec (by rfl) init fun σ₂ k₂ h₂ ↦ ?_
  obtain ⟨acc2, frame2, same2⟩ := h₂
  have frame12 := frame1.trans frame2
  simp only [List.length_cons] at ptrBelow
  have goodAcc : ∀ j, GoodField S E R (foldArcChildMax R lo ((first :: rest).take (j + 1))) :=
    fun j ↦ foldArcChildMax_good lo _ fun f hf ↦ goodChildren f (List.mem_of_mem_take hf)
  have goodChild : ∀ j < rest.length, GoodField S E R (rest.getD j none) := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ hj]
    exact goodChildren _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
  exact foldLoop_gen (fs := rest) (vb := vb + 1) (addr := fun j ↦ addr (j + 1))
    (acc := fun j ↦ foldArcChildMax R lo ((first :: rest).take (j + 1)))
    (merge := mergeArcFieldMax R lo) space (foldMaxBody_spec space positive)
    (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g1 g2 ↦
      foldMaxBody_gen space positive h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hS hR hE two four hlo g1 g2)
    (by omega) (by omega)
    (fun j hj ↦ by
      simp only [List.take_succ_cons, foldArcChildMax]
      exact foldl_take_succ _ none rest first j hj)
    (fun j hj ↦ accRoom (j + 1) (by simp only [List.length_cons]; omega))
    (fun j hj ↦ by
      have := scrRoom (j + 1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ] at this
      exact this)
    (control.frame (by omega) frame12) (by cell_read [same2.read]) (by cell_read [same2.read])
    (fun j hj ↦ by
      show σ₂.memory _ = some (.word (BitVec.ofNat w (addr (j + 1))))
      rw [show vb + 1 + j = vb + (j + 1) by omega,
        frame12.keeps.read (by omega) (by omega) (by omega)]
      exact ptrs (j + 1) (by simp only [List.length_cons]; omega))
    (fun j hj ↦ by
      have := (children (j + 1) (by simp only [List.length_cons]; omega)).frame
        (frame12.keeps.same le_rfl (Or.inl le_rfl))
      rw [List.getD_cons_succ] at this
      exact this)
    acc2 goodAcc goodChild

public theorem cbFoldMax_good {R lo : ℝ} {fs : List (Option (List (ℝ × (ℝ × ℝ))))}
    (goodChildren : ∀ f ∈ fs, GoodField S E R f) : GoodField S E R (foldArcChildMax R lo fs) :=
  foldArcChildMax_good lo fs goodChildren

end FoldMax

section Regression

variable {S : Set (ℝ × ℝ)} {E : Set ℝ}

public theorem foldMin_three_regression (R lo : ℝ) (a b c : List (ℝ × (ℝ × ℝ)))
    (ga : GoodPieces S E R a) (gb : GoodPieces S E R b) (gc : GoodPieces S E R c) :
    foldArcChildMin R lo ([some a, some b, some c].take 1) = some a ∧
      foldArcChildMin R lo ([some a, some b, some c].take 2) =
        some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo a b)) ∧
      foldArcChildMin R lo [some a, some b, some c] =
        some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo
          (coalesceArcEnds (mergeLowerEnvelopeLists true R lo a b)) c)) ∧
      GoodField S E R (foldArcChildMin R lo [some a, some b, some c]) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  refine cbFoldMin_good fun f hf ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> intro ps h <;> cases h <;> assumption

end Regression

#print axioms pairMergeEnvelopes_good
#print axioms ownLeaves_good
#print axioms ownRound_good
#print axioms pairStep_gen
#print axioms roundBody_gt
#print axioms roundLoop_gen
#print axioms envRoundsBody_gt
#print axioms envRoundsProgram_gen
#print axioms envelopeConstruct_gen
#print axioms ownBuild_gen
#print axioms ownField_gen
#print axioms cacheOwn74_gen
#print axioms cacheOwn74_safe
#print axioms foldLoop_gen
#print axioms foldMaxBody_absent_gen
#print axioms foldMaxBody_gen
#print axioms foldMaxInit_spec
#print axioms foldMaxInit_gen
#print axioms cbFoldMax_gen
#print axioms cbFoldMax_good
#print axioms foldMin_three_regression

end UDG.Ram.BaseNPOwnEnv
