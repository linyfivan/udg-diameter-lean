module

public import EnvelopePairStepRamAudit
public import BottomUpLowerEnvelopeAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def BlockArray {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → ℕ → ℕ → ℕ → List (List (ℝ × (ℝ × ℝ))) → Prop
  | _, _, _, _, [] => True
  | E, C, Lp, s, e :: es => ArcRecordWords memory E C e ∧
      memory (BitVec.ofNat w Lp) = some (.word (BitVec.ofNat w e.length)) ∧
      BlockArray memory (E + s) (C + 2 * s) (Lp + 1) s es

public theorem BlockArray.congr {w : ℕ} {before after : BitVec w → Option (Value w)} :
    ∀ (envs : List (List (ℝ × (ℝ × ℝ)))) (E C Lp s : ℕ), (∀ e ∈ envs, e.length ≤ s) →
      (∀ a, (E ≤ a ∧ a < E + envs.length * s) ∨ (C ≤ a ∧ a < C + 2 * (envs.length * s)) ∨
        (Lp ≤ a ∧ a < Lp + envs.length) → after (BitVec.ofNat w a) = before (BitVec.ofNat w a)) →
      BlockArray before E C Lp s envs → BlockArray after E C Lp s envs
  | [], _, _, _, _, _, _, _ => trivial
  | e :: es, E, C, Lp, s, sizes, same, ⟨words, len, rest⟩ => by
    have he := sizes e (by simp)
    have hmul : (es.length + 1) * s = es.length * s + s := Nat.succ_mul _ _
    simp only [List.length_cons] at same
    refine ⟨ArcRecordWords.congr (fun a ha ↦ same a ?_) words,
      (same Lp (Or.inr (Or.inr ⟨le_rfl, by omega⟩))).trans len,
      BlockArray.congr es (E + s) (C + 2 * s) (Lp + 1) s (fun x hx ↦ sizes x (by simp [hx]))
        (fun a ha ↦ same a ?_) rest⟩
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

@[expose] public def roundBody (wantMin : Bool) (W Q : ℕ) : Stmt :=
  .seq (pairStep wantMin W Q) (loadRankArcControl 6 7 (Q + 7))

@[expose] public def roundLoop (wantMin : Bool) (W Q : ℕ) : Stmt :=
  .seq (loadRankArcControl 6 7 (Q + 7)) (.loop 6 (roundBody wantMin W Q))

@[expose] public def roundWrites (W Q scrCap : ℕ) (P : PairState) (m : ℕ) : Set ℕ :=
  Ico W (W + 17) ∪ Ico Q (Q + 8) ∪ Ico P.scrE (P.scrE + scrCap) ∪ Ico P.scrC (P.scrC + 2 * scrCap) ∪
    Ico P.outE (P.outE + 2 * (m * P.s)) ∪ Ico P.outC (P.outC + 4 * (m * P.s)) ∪
    Ico P.outLen (P.outLen + m)

public structure RoundLayout (w W Q scrCap : ℕ) (P : PairState) (m : ℕ) : Prop where
  work : W + 17 ≤ Q
  lens : Q + 12 ≤ P.lenPtr
  lenOut : P.lenPtr + 2 * m ≤ P.outLen
  inputs : P.outLen + m ≤ P.pL
  centers : P.pL + 2 * (m * P.s) ≤ P.qL
  scratch : P.qL + 4 * (m * P.s) ≤ P.scrE
  scrOrdered : P.scrE + scrCap ≤ P.scrC
  outAbove : P.scrC + 2 * scrCap ≤ P.outE
  outOrdered : P.outE + 2 * (m * P.s) ≤ P.outC
  fits : P.outC + 4 * (m * P.s) < 2 ^ w
  scrRoom : 4 * P.s ≤ scrCap

set_option maxHeartbeats 8000000 in

public theorem roundLoop_core {w W Q scrCap : ℕ} {wantMin : Bool} {lo R top : ℝ}
    {tape : BitTape} {cursor : ℕ} (positive : lo < top) :
    ∀ (m : ℕ) (envs : List (List (ℝ × (ℝ × ℝ)))) (σ : Store w) (P : PairState),
      envs.length = 2 * m → P.pairs = m → RoundLayout w W Q scrCap P m →
      PairCells σ.memory Q P lo R → BlockArray σ.memory P.pL P.qL P.lenPtr P.s envs →
      (∀ e ∈ envs, e.length ≤ P.s ∧ ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top e) →
      (∀ x ∈ pairMergeEnvelopes wantMin R lo envs, x.length ≤ 2 * P.s) →
      σ.reg 6 = some (.word (BitVec.ofNat w m)) →
      ∃ (k : ℕ) (out : Store w),
        Exec tape (.loop 6 (roundBody wantMin W Q)) σ cursor k (.normal out cursor) ∧
        BlockArray out.memory P.outE P.outC P.outLen (2 * P.s) (pairMergeEnvelopes wantMin R lo envs) ∧
        (∀ x ∈ pairMergeEnvelopes wantMin R lo envs,
          ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x) ∧
        PairCells out.memory Q (PairState.advance^[m] P) lo R ∧
        RankArcMemoryPreserved (roundWrites W Q scrCap P m) σ.memory out.memory ∧
        k ≤ 302 * (envs.map List.length).sum + 144 * m + 1
  | 0, envs, σ, P, len, _, _, cells, _, _, _, r6 => by
    have : envs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst this
    exact ⟨1, σ, Exec.loopExit (by simpa using r6), trivial, by simp [pairMergeEnvelopes], cells,
      RankArcMemoryPreserved.refl _ _, by simp⟩
  | m + 1, envs, σ, P, len, pairsEq, layout, cells, blocks, good, caps, r6 => by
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
    obtain ⟨lw, ll, llo, lin, lc, lsc, lso, loa, loo, lf, lsr⟩ := layout
    have hm : (m + 1) * P.s = m * P.s + P.s := Nat.succ_mul _ _
    simp only [List.length_cons] at len
    have lenRest : rest.length = 2 * m := by omega
    have restMul : rest.length * P.s = 2 * (m * P.s) := by rw [lenRest]; ring
    obtain ⟨k1, s1, run1, words1, len1, cells1, valid1, size1, kept1, cost1⟩ :=
      pairStep_exec (W := W) (Q := Q) (scrCap := scrCap) (cap := 2 * P.s) (P := P) (wantMin := wantMin)
        (lo := lo) (R := R) (top := top) (f := f) (g := g) (left := a) (right := b) (σ := σ) (tape := tape)
        (cursor := cursor) lw ll (by omega) (by omega) (by omega) (by omega) (by omega) lso loa
        (by omega) (by omega) (by omega) (by omega) (by omega) positive aSize bSize (by omega) capA
        aValid bValid cells al bl aw bw
    obtain ⟨s2, reload, s2r6, m2, _⟩ := loadRankArcControl_exec (σ := s1) (slot := Q + 7) (tape := tape)
      (cursor := cursor) 6 7 (by omega) cells1.pairs
    have advPairs : P.advance.pairs = m := by simp [PairState.advance, pairsEq]
    have layout' : RoundLayout w W Q scrCap P.advance m := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [PairState.advance]) <;> omega
    have pairOut : ∀ x, x < 2 ^ w → (x < P.scrE ∧ P.outLen + 1 ≤ x ∧ Q + 12 ≤ x) →
        s2.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) := by
      intro x xFits h
      rw [m2, kept1 x xFits (by
        simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or, not_and_or,
          not_le, not_lt]
        omega)]
    have pairOutLens : ∀ x, x < 2 ^ w → (Q + 12 ≤ x ∧ x < P.outLen) →
        s2.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) := by
      intro x xFits h
      rw [m2, kept1 x xFits (by
        simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or, not_and_or,
          not_le, not_lt]
        omega)]
    have restBlocks2 : BlockArray s2.memory P.advance.pL P.advance.qL P.advance.lenPtr P.advance.s rest := by
      have e1 : P.advance.pL = P.pL + P.s + P.s := by simp only [PairState.advance]; ring
      have e2 : P.advance.qL = P.qL + 2 * P.s + 2 * P.s := by simp only [PairState.advance]; ring
      have e3 : P.advance.lenPtr = P.lenPtr + 1 + 1 := by simp only [PairState.advance]
      have e4 : P.advance.s = P.s := rfl
      rw [e1, e2, e3, e4]
      refine BlockArray.congr rest _ _ _ _ (fun x hx ↦ (good x (by simp [hx])).1) (fun x hx ↦ ?_) restBlocks
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pairOut x (by omega) ⟨by omega, by omega, by omega⟩
      · exact pairOut x (by omega) ⟨by omega, by omega, by omega⟩
      · exact pairOutLens x (by omega) ⟨by omega, by omega⟩
    obtain ⟨k2, out, run2, blocks2, valid2, cells2, kept2, cost2⟩ :=
      roundLoop_core positive m rest s2 P.advance lenRest advPairs layout' (by rw [m2]; exact cells1)
        restBlocks2 (fun e he ↦ good e (by simp [he])) (fun x hx ↦ caps x (by simp only [pairMergeEnvelopes, List.mem_cons]; exact Or.inr hx))
        (by rw [s2r6, advPairs])
    have nonzero : BitVec.ofNat w (m + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show m + 1 < 2 ^ w by omega)] at this
    have body : Exec tape (roundBody wantMin W Q) σ cursor (k1 + 2) (.normal s2 cursor) :=
      Exec.seqNormal run1 reload
    have outRegion : ∀ x, x < 2 ^ w → x ∉ roundWrites W Q scrCap P.advance m →
        out.memory (BitVec.ofNat w x) = s1.memory (BitVec.ofNat w x) := by
      intro x xFits clean
      rw [kept2 x xFits clean, m2]
    have notLater : ∀ x, x < 2 ^ w → ((P.outE ≤ x ∧ x < P.outE + 2 * P.s) ∨
        (P.outC ≤ x ∧ x < P.outC + 4 * P.s) ∨ x = P.outLen) →
        x ∉ roundWrites W Q scrCap P.advance m := by
      intro x xFits h
      simp only [roundWrites, PairState.advance, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le,
        not_lt]
      omega
    refine ⟨k1 + 2 + 2 + k2, out, Exec.loopNormal (v := BitVec.ofNat w (m + 1)) r6 nonzero body run2,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pairMergeEnvelopes]
      refine ⟨ArcRecordWords.congr (fun x hx ↦ ?_) words1, ?_, ?_⟩
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact outRegion x (by omega) (notLater x (by omega) (by omega))
      · rw [outRegion _ (by omega) (notLater _ (by omega) (Or.inr (Or.inr rfl)))]
        exact len1
      · have e1 : P.advance.outE = P.outE + 2 * P.s := rfl
        have e2 : P.advance.outC = P.outC + 2 * (2 * P.s) := by simp only [PairState.advance]; ring
        have e3 : P.advance.outLen = P.outLen + 1 := rfl
        rw [e1, e2, e3] at blocks2
        exact blocks2
    · intro x hx
      simp only [pairMergeEnvelopes, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, valid1⟩
      · exact valid2 x hx
    · rw [Function.iterate_succ_apply]
      exact cells2
    · intro x xFits clean
      simp only [roundWrites, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt] at clean
      rw [kept2 x xFits (by
          simp only [roundWrites, PairState.advance, Set.mem_union, Set.mem_Ico, not_or, not_and_or,
            not_le, not_lt]
          omega), m2,
        kept1 x xFits (by
          simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or, not_and_or,
            not_le, not_lt]
          omega)]
    · simp only [List.map_cons, List.sum_cons]
      omega

public theorem roundLoop_exec {w W Q scrCap m : ℕ} {wantMin : Bool} {lo R top : ℝ}
    {envs : List (List (ℝ × (ℝ × ℝ)))} {σ : Store w} {P : PairState} {tape : BitTape} {cursor : ℕ}
    (positive : lo < top) (len : envs.length = 2 * m) (pairsEq : P.pairs = m)
    (layout : RoundLayout w W Q scrCap P m) (cells : PairCells σ.memory Q P lo R)
    (blocks : BlockArray σ.memory P.pL P.qL P.lenPtr P.s envs)
    (good : ∀ e ∈ envs, e.length ≤ P.s ∧ ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top e)
    (caps : ∀ x ∈ pairMergeEnvelopes wantMin R lo envs, x.length ≤ 2 * P.s) :
    ∃ (k : ℕ) (out : Store w), Exec tape (roundLoop wantMin W Q) σ cursor k (.normal out cursor) ∧
      BlockArray out.memory P.outE P.outC P.outLen (2 * P.s) (pairMergeEnvelopes wantMin R lo envs) ∧
      (∀ x ∈ pairMergeEnvelopes wantMin R lo envs,
        ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x) ∧
      PairCells out.memory Q (PairState.advance^[m] P) lo R ∧
      RankArcMemoryPreserved (roundWrites W Q scrCap P m) σ.memory out.memory ∧
      k ≤ 302 * (envs.map List.length).sum + 144 * m + 3 := by
  have fits : Q + 7 < 2 ^ w := by
    have := layout.fits; have := layout.lens; have := layout.lenOut; have := layout.inputs
    have := layout.centers; have := layout.scratch; have := layout.scrOrdered; have := layout.outAbove
    have := layout.outOrdered; omega
  obtain ⟨s0, e0, r6, m0, _⟩ := loadRankArcControl_exec (σ := σ) (slot := Q + 7) (tape := tape)
    (cursor := cursor) 6 7 fits cells.pairs
  obtain ⟨k, out, run, blocks', valid', cells', kept', cost'⟩ :=
    roundLoop_core (tape := tape) (cursor := cursor) (wantMin := wantMin) positive m envs s0 P len pairsEq
      layout (by rw [m0]; exact cells) (by rw [m0]; exact blocks) good caps (by rw [r6, pairsEq])
  exact ⟨2 + k, out, Exec.seqNormal e0 run, blocks', valid', cells',
    fun x xFits clean ↦ by rw [kept' x xFits clean, m0], by omega⟩

#print axioms BlockArray.congr
#print axioms roundLoop_core
#print axioms roundLoop_exec

end BaselineAudit
