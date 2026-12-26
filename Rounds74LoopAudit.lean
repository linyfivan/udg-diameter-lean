module

public import Global74RoundDriverAudit
public import Expect74TableAudit
public import Bfs74SeedsAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section statement
variable {n : ℕ}

@[expose] public def rounds74LoopPost (Kof : ℕ → RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦
      Holds m' dir74Ans (answerAfter74 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m m' ∧
      ∃ rs : (j : Fin ctx.rounds) → RoundRun74 ctx L j (view74Draw ctx j raw),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → (rs j).ValidSlices (Kof n)) ∧
        k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) + cg * (ctx.activeRounds + 1)

public theorem rounds74LoopSpec_iff
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) :
    Rounds74LoopSpec Ready bfs T Kof prog cg ↔
      (BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) →
        ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
          (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j0 : Fin ctx.rounds)
          (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
          0 < n → (j0 : ℕ) = 0 → RoundState74 Ready ctx L raw j0 ans0 m →
          MemSpec prog m (rounds74LoopPost Kof cg ctx L raw ans0 m)) :=
  Iff.rfl

@[expose] public def Rounds74LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j0 : Fin ctx.rounds) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ≤ n →
    RoundState74 Ready ctx L raw j0 ans0 m →
    MemSpec prog m (rounds74LoopPost Kof cg ctx L raw ans0 m)

public theorem Rounds74LoopSpecAt.spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {prog : Stmt} {cg : ℕ}
    (h : Rounds74LoopSpecAt Ready bfs T Kof prog cg) (hR : ReadyAnsFrame74 Ready)
    (pre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
      (m : Mem (wordWidth 96 n)), RoundState74 Ready ctx L raw j ans m →
      ans < 2 ^ wordWidth 96 n ∧ ctx.Δ ≤ n) :
    Rounds74LoopSpec Ready bfs T Kof prog cg := by
  rw [rounds74LoopSpec_iff]
  intro hbfs hT n ctx L raw j0 ans0 m npos hj0 rs
  obtain ⟨ha, hΔ⟩ := pre ctx L raw j0 ans0 m rs
  exact h hbfs hT hR ctx L raw j0 ans0 m npos hj0 ha hΔ rs

public theorem rounds74LoopPost_cost {Kof : ℕ → RoundConsts74} {cg : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {ans0 : ℕ}
    {m m' : Mem (wordWidth 96 n)} {k : ℕ}
    (h : rounds74LoopPost Kof cg ctx L raw ans0 m k m') :
    k ≤ roundsCost74 (Kof n) cg ctx L raw + cg * (ctx.activeRounds + 1) := by
  obtain ⟨-, -, -, rs, hv, hk⟩ := h
  exact hk.trans (Nat.add_le_add_right (roundsLoop_le_roundsCost74 (Kof n) cg raw rs hv) _)

end statement

@[expose] public def rlInit : Stmt :=
  .seq (storeConstCell 0 176) (copyWordCell 203 177)

@[expose] public def rlTail : Stmt :=
  .seq (addConstCell 176 176 1) (subConstCell 177 177 1)

@[expose] public def rlBody (drv : Stmt) : Stmt := .seq drv rlTail

@[expose] public def rounds74Of (drv : Stmt) : Stmt :=
  .seq rlInit (whileCell 177 (rlBody drv))

@[expose] public def rounds74 : Stmt := rounds74Of (round74Driver bfs74)

section glue
variable {w : ℕ}

public theorem rlInit_spec {m : Mem w} {A : ℕ} (big : 256 < 2 ^ w) (cA : Holds m 203 A) :
    MemSpec rlInit m fun k m' ↦ Holds m' 176 0 ∧ Holds m' 177 A ∧
      FrameOn (fun a ↦ a = 176 ∨ a = 177) m m' ∧ k ≤ 7 := by
  unfold rlInit
  mstep storeConstCell_spec (k := 0) (dst := 176)
  mlast copyWordCell_spec (src := 203) (dst := 177) (by cell_read)
  exact ⟨by vr_read, by vr_read cA, by vr_frame, by omega⟩

public theorem rlTail_spec {m : Mem w} {d i : ℕ} (big : 256 < 2 ^ w)
    (c176 : Holds m 176 d) (c177 : Holds m 177 (i + 1)) :
    MemSpec rlTail m fun k m' ↦ Holds m' 176 (d + 1) ∧ Holds m' 177 i ∧
      FrameOn (fun a ↦ a = 176 ∨ a = 177) m m' ∧ k ≤ 12 := by
  unfold rlTail
  mstep addConstCell_spec (dst := 176) (aSlot := 176) (k := 1) (a := d) c176
  mlast subConstCell_spec (dst := 177) (aSlot := 177) (k := 1) (a := i + 1) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

end glue

section frames
variable {n : ℕ}

public theorem rl_active_lt (ctx : Section74Context n) (hΔ : ctx.Δ ≤ n) :
    ctx.activeRounds < 2 ^ wordWidth 96 n := by
  have h := ctx.activeRounds_succ_le_rounds
  have hr : ctx.rounds = 5 * ctx.Δ + 1 := rfl
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  omega

public theorem rl_sub_drv (a : ℕ)
    (h : a < 176 ∨ (ctl74Piece ≤ a ∧ a < low74Dir) ∨ a = dir74Ans ∨
      (cstackBase ≤ a ∧ a < seg n) ∨ (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) :
    a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < segBase n 27) := by
  have e : low74Dir = 192 := rfl
  rcases h with h | h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

public theorem rl_sub_tail (a : ℕ) (h : a = 176 ∨ a = 177) :
    a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < segBase n 27) := by
  have e : low74Dir = 192 := rfl
  exact Or.inl (by omega)

public theorem rl_state_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (hR : ReadyAnsFrame74 Ready) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {ans : ℕ}
    {m m' : Mem (wordWidth 96 n)} (h : RoundState74 Ready ctx L raw j ans m)
    (F : FrameOn (fun a ↦ a = 176 ∨ a = 177) m m') :
    RoundState74 Ready ctx L raw j ans m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have nW : ∀ a, a < 176 ∨ 177 < a → ¬ (a = 176 ∨ a = 177) := fun a h ↦ by omega
  have e1 : low74Dir = 192 := rfl
  have e2 : dir74Ans = 208 := rfl
  have e3 : cstackBase = 256 := rfl
  have e4 : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  refine ⟨pc_static h.static F (fun a ha ↦ Or.inl (by rcases ha with ha | ha <;> omega)), ?_,
    ⟨h.bits.1, fun x ↦ ?_⟩, ?_, fun hj ↦ ?_⟩
  · exact hR ctx m m' h.ready (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
  · have hb := h.bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega) (nW _ (by omega))).trans
      (h.bits.2 x)
  · exact rd_hold F h.answer (by omega) (nW _ (by omega))
  · have cN := h.static.valid.count_le
    rcases rd_banks n (j : ℕ) with ⟨b1, -, -⟩ | ⟨b1, -, -⟩
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u ↦ nW a (by omega)) (by omega) cN
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u ↦ nW a (by omega)) (by omega) cN

public theorem rl_sum_update {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} (cg : ℕ)
    (rs : (j : Fin ctx.rounds) → RoundRun74 ctx L j (view74Draw ctx j raw)) (jd : Fin ctx.rounds)
    (r : RoundRun74 ctx L jd (view74Draw ctx jd raw)) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < (jd : ℕ) + 1 then
        roundWork74 (Function.update rs jd r j) + roundGlue74 cg (Function.update rs jd r j)
        else 0) =
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < (jd : ℕ) then
        roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) + (roundWork74 r + roundGlue74 cg r) := by
  have key : ∀ j : Fin ctx.rounds, (if (j : ℕ) < (jd : ℕ) + 1 then
      roundWork74 (Function.update rs jd r j) + roundGlue74 cg (Function.update rs jd r j)
      else 0) = (if (j : ℕ) < (jd : ℕ) then roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) +
        (if j = jd then roundWork74 r + roundGlue74 cg r else 0) := by
    intro j
    by_cases hj : j = jd
    · subst hj
      simp
    · have hne : (j : ℕ) ≠ jd := fun e ↦ hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      by_cases h : (j : ℕ) < jd
      · have h' : (j : ℕ) < jd + 1 := by omega
        simp [h, h', hj]
      · have h' : ¬ (j : ℕ) < jd + 1 := by omega
        simp [h, h', hj]
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_add_distrib]
  congr 1
  simp

end frames

section loop
variable {n : ℕ}

@[expose] public def RlInv (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (ans0 : ℕ)
    (m0 : Mem (wordWidth 96 n)) (i : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState74 Ready ctx L raw jj (answerAfter74 ctx L ans0 d) m) ∧
    answerAfter74 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (fun a ↦ a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m0 m ∧
    ∃ rs : (j : Fin ctx.rounds) → RoundRun74 ctx L j (view74Draw ctx j raw),
      (∀ j : Fin ctx.rounds, (j : ℕ) < d → (rs j).ValidSlices (Kof n)) ∧
      a ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < d then
        roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) + 16 * d

public theorem rl_step
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Global74RoundDriverSpecAt Ready bfs T Kof drv cg) (hbfs : BfsSeeds74 Ready bfs T)
    (hT : ∀ n, (Kof n).T = T) (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {ans0 : ℕ}
    {m0 : Mem (wordWidth 96 n)} (npos : 0 < n) {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv Ready Kof cg ctx L raw ans0 m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦ RlInv Ready Kof cg ctx L raw ans0 m0 i m' (a + k + 4) := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, rs, hv, ha⟩ := h
  have hbig := word_big n
  have hr := ctx.activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin ctx.rounds, (jd : ℕ) = d := ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin ctx.rounds, (jd' : ℕ) = jd + 1 := ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  have c176 : ctl74Round = 176 := rfl
  have c178 : ctl74Piece = 178 := rfl
  unfold rlBody
  refine MemSpec.bind (hD hbfs hT hR ctx L raw jd jd' (answerAfter74 ctx L ans0 jd) m npos
    (by omega) hjd' h176 hlt S) ?_
  rintro kD mD ⟨r, hr', S', same, FD, ck⟩
  have d176 : Holds mD 176 jd := Holds.of_same h176 same (by omega) (by omega) (by omega)
  have d177 : Holds mD 177 (i + 1) := Holds.of_same h177 same (by omega) (by omega) (by omega)
  refine MemSpec.mono (rlTail_spec (by omega) d176 d177) ?_
  rintro kT mT ⟨t176, t177, FT, ckT⟩
  have e2 : answerAfter74 ctx L ans0 ((jd : ℕ) + 1) =
      max (answerAfter74 ctx L ans0 jd) (roundReadout74 ctx L jd) := by
    rw [answerAfter74]
  refine ⟨(jd : ℕ) + 1, by omega, t177, t176, ?_, ?_, ?_, Function.update rs jd r, ?_, ?_⟩
  · intro jj hjj
    have e : jj = jd' := Fin.ext (hjj.trans hjd'.symm)
    subst e
    rw [e2]
    exact rl_state_frame hR S' FT
  · rw [e2]
    exact rd_ans_lt S.static npos jd hlt (largePieces74 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono rl_sub_drv).trans (FT.mono rl_sub_tail))
  · intro j hj
    by_cases e : j = jd
    · subst e
      rw [Function.update_self]
      exact hr'
    · have hne : (j : ℕ) ≠ jd := fun h ↦ e (Fin.ext h)
      rw [Function.update_of_ne e]
      exact hv j (by omega)
  · rw [rl_sum_update cg rs jd r]
    omega

public theorem rounds74Of_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Global74RoundDriverSpecAt Ready bfs T Kof drv cg) (hcg : 16 ≤ cg) :
    Rounds74LoopSpecAt Ready bfs T Kof (rounds74Of drv) cg := by
  intro hbfs hT hR n ctx L raw j0 ans0 m npos hj0 hans hΔ rs
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds74Of rounds74LoopPost
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv Ready Kof cg ctx L raw ans0 m ctx.activeRounds mI 0 := by
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono rl_sub_tail,
      fun j ↦ rdRun74 ctx L j raw (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, [], [], fun _ ↦ ∅, fun _ ↦ ∅⟩)
        (fun q ↦ PieceRun74.dummy q),
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), Nat.zero_le _⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc (RlInv Ready Kof cg ctx L raw ans0 m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step hD hbfs hT hR npos h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, rs', hv, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  exact ⟨SA.answer, SA.static, FL, rs', hv, by omega⟩

end loop

section concrete

public theorem rounds74_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds74LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds74 12100 :=
  rounds74Of_spec (round74Driver_spec rep Cpos C1pos lin (bfsSteps74 bs74CB)) (by norm_num)

public theorem rounds74_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧
      Rounds74LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
        (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds74 12100 := by
  obtain ⟨C, C1, Cpos, C1pos, h⟩ := round74Driver_constants ε hε
  exact ⟨C, C1, Cpos, C1pos,
    rounds74Of_spec (h (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB))
      (by norm_num)⟩

public theorem rounds74_run {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j0 : Fin ctx.rounds) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)) (npos : 0 < n) (hj0 : (j0 : ℕ) = 0)
    (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ≤ n)
    (rs : RoundState74 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw j0 ans0 m) :
    MemSpec rounds74 m fun k m' ↦
      Holds m' dir74Ans (max ans0 ((Finset.range ctx.activeRounds).sup (roundReadout74 ctx L))) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ roundsCost74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) 12100 ctx L raw +
        12100 * (ctx.activeRounds + 1) := by
  refine MemSpec.mono (rounds74_spec rep Cpos C1pos lin bfs74_seeds (fun _ ↦ rfl)
    bfsReady74_ansFrame ctx L raw j0 ans0 m npos hj0 hans hΔ rs) fun k m' h ↦ ?_
  have hc := rounds74LoopPost_cost h
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [answerAfter74_eq_sup] at h1
  exact ⟨h1, h2, h3, hc⟩

end concrete

#print axioms rounds74LoopSpec_iff
#print axioms Rounds74LoopSpecAt.spec
#print axioms rounds74LoopPost_cost
#print axioms rlInit_spec
#print axioms rlTail_spec
#print axioms rl_active_lt
#print axioms rl_sub_drv
#print axioms rl_sub_tail
#print axioms rl_state_frame
#print axioms rl_sum_update
#print axioms rl_step
#print axioms rounds74Of_spec
#print axioms rounds74_spec
#print axioms rounds74_constants
#print axioms rounds74_run

end BaselineAudit
