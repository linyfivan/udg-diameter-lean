module

public import BeyondImp037SmPieceAudit
public import BeyondImp035SmallAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Small

open BaselineAudit ImproveAudit UDG.Ram BeyondImp035Partition BeyondImp035Flags
  BeyondImp035Small BeyondImp037SmPiece BeyondImp037SmallBridge BeyondImp037Param

@[expose] public def smallLoopWith (P : Stmt) : Stmt :=
  .seq small74Setup (whileCell 176
    (.seq smTest35 (.seq (iteCell 187 skipStmt P)
      (.seq (addConstCell 180 180 1) (subConstCell 176 176 1)))))

@[expose] public def smBody37 : Stmt :=
  .seq smTest35
  (.seq (iteCell 187 skipStmt smPiece37)
  (.seq (addConstCell 180 180 1) (subConstCell 176 176 1)))

@[expose] public def small37 : Stmt := .seq small74Setup (whileCell 176 smBody37)

public theorem small37_eq : small37 = smallLoopWith smPiece37 ∧ small35 = smallLoopWith smPiece :=
  ⟨rfl, rfl⟩

public theorem smBody37_eq :
    smBody37 = .seq smTest35 (.seq (iteCell 187 skipStmt smPiece37)
      (.seq (addConstCell 180 180 1) (subConstCell 176 176 1))) ∧
    smBody35 = .seq smTest35 (.seq (iteCell 187 skipStmt smPiece)
      (.seq (addConstCell 180 180 1) (subConstCell 176 176 1))) :=
  ⟨rfl, rfl⟩

@[expose] public noncomputable def smStepCost37 {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  (if Small35 L ctx.Δ p then smPieceBound37 cSm37 ctx L p else 0) + 104

@[expose] public noncomputable def smCostIdx37 {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) : ℕ :=
  if h : j < L.count then smStepCost37 ctx L ⟨j, h⟩ else 0

public structure SmInv37 {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m0 : Mem (wordWidth 96 n)) (e0 i : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  le : i ≤ L.count
  c176 : Holds m 176 i
  c180 : Holds m 180 (L.count - i)
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c183 : Holds m 183 (regionBase n .staticData + 12 * (n + 1) + 16)
  c208 : Holds m 208 (smAcc35 ctx L e0 (L.count - i))
  frame : FrameOn (smW37 n) m0 m

public theorem smInv37_of_smInv {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {e0 : ℕ} (I : SmInv ctx L m0 e0 L.count m) :
    SmInv37 ctx L m0 e0 L.count m := by
  refine ⟨I.le, I.c176, I.c180, I.c177, I.c178, I.c179, I.c183, ?_,
    I.frame.mono fun x hx ↦ Or.inr hx⟩
  have := I.c208
  rw [Nat.sub_self, smAcc_zero] at this
  rw [Nat.sub_self, smAcc35_zero]
  exact this

public theorem smStep37 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 : Mem (wordWidth 96 n)} {e0 : ℕ} (h0 : Static74 m0 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (i : ℕ) (m : Mem (wordWidth 96 n))
    (I : SmInv37 ctx L m0 e0 (i + 1) m) :
    MemSpec smBody37 m fun k m' ↦
      SmInv37 ctx L m0 e0 i m' ∧ k ≤ smCostIdx37 ctx L (L.count - 1 - i) := by
  have hΔ : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have h : Static74 m ctx L := sm37_static h0 I.frame fun x hx ↦ hx
  have hv := h.valid
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have cn := hv.count_le
  have ile := I.le
  obtain ⟨p, hp⟩ : ∃ p : Fin L.count, (p : ℕ) = L.count - (i + 1) :=
    ⟨⟨L.count - (i + 1), by omega⟩, rfl⟩
  have fit := segments_fit n
  have low := low_le_seg n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have hacc := smAcc35_le (L := L) hc e0 (L.count - (i + 1))
  have hacc_lt : smAcc35 ctx L e0 (L.count - (i + 1)) < 2 ^ wordWidth 96 n := by
    have : max e0 n < 2 ^ wordWidth 96 n := max_lt he (by omega)
    omega
  have c180m : Holds m 180 p := by
    rw [hp]
    exact I.c180
  unfold smBody37
  refine MemSpec.bind (smTest35_spec h hΔ p I.c183 c180m) ?_
  rintro k1 m1 ⟨cell187, f1, rfl⟩
  have F1 : FrameOn (smW37 n) m0 m1 :=
    I.frame.trans (f1.mono fun x hx ↦ by unfold smW37 smW; omega)
  have h1 : Static74 m1 ctx L := sm37_static h0 F1 fun x hx ↦ hx
  have c180 : Holds m1 180 p := c180m.frameOn f1 (by omega) (by omega)
  have c177 := I.c177.frameOn f1 (by omega) (by omega)
  have c178 := I.c178.frameOn f1 (by omega) (by omega)
  have c179 := I.c179.frameOn f1 (by omega) (by omega)
  have c208 := I.c208.frameOn f1 (by omega) (by omega)
  refine MemSpec.bind (Q₁ := fun k m' ↦ Holds m' 208 (smAcc35 ctx L e0 (L.count - i)) ∧
      FrameOn (fun x ↦ smWp37 n x ∨ x = 208) m1 m' ∧
      k ≤ (if Small35 L ctx.Δ p then smPieceBound37 cSm37 ctx L p else 0) + 5) ?_ ?_
  · by_cases hs : Small35 L ctx.Δ p
    · rw [ite_eq_left hs] at cell187
      refine MemSpec.iteCell_nonzero cell187 (ofNat_word_ne_zero (by norm_num) (by omega))
        (MemSpec.mono (smPiece37_spec h1 p hs hsq c180 c177 c178 c179 c208 hacc_lt) ?_)
      rintro k m' ⟨h208, f, hk⟩
      refine ⟨?_, f, by rw [ite_eq_left hs]; omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, ite_eq_left hs, hp]
      exact h208
    · rw [ite_eq_right hs] at cell187
      refine MemSpec.iteCell_zero (by rw [cell187]; rfl) (MemSpec.mono (skipStmt_spec m1) ?_)
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨?_, FrameOn.refl _ _, by split_ifs; omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, ite_eq_right hs, hp]
      exact c208
  · rintro k2 m2 ⟨h208, f2, hk2⟩
    have F2 : FrameOn (fun x ↦ (184 ≤ x ∧ x < 188) ∨ smWp37 n x ∨ x = 208) m m2 :=
      (f1.mono fun x hx ↦ Or.inl hx).trans (f2.mono fun x hx ↦ Or.inr hx)
    have j180 : Holds m2 180 (L.count - (i + 1)) :=
      I.c180.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j176 : Holds m2 176 (i + 1) :=
      I.c176.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j177 := I.c177.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j178 := I.c178.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j179 := I.c179.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j183 := I.c183.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have Fm : FrameOn (smW37 n) m0 m2 := I.frame.trans (F2.mono fun x hx ↦ by
      rcases hx with hx | hx
      · unfold smW37 smW; omega
      · exact smWp37_sub hx)
    have hci : smCostIdx37 ctx L (L.count - 1 - i) = smStepCost37 ctx L p := by
      unfold smCostIdx37
      rw [dite_eq_left (by omega)]
      congr 1
      exact Fin.ext (by simp only; omega)
    mstep addConstCell_spec j180
    mlast subConstCell_spec (by vr_read j176)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read j177, by vr_read j178, by vr_read j179,
      by vr_read j183, by vr_read h208, ?_⟩, ?_⟩
    · exact (Fm.update (by omega) (by unfold smW37 smW; omega)).update (by omega)
        (by unfold smW37 smW; omega)
    · rw [hci]
      unfold smStepCost37
      omega

public theorem sm_sum_eq37 {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ i ∈ Finset.range L.count, (smCostIdx37 ctx L (L.count - 1 - i) + 4) =
      ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) :=
  calc ∑ i ∈ Finset.range L.count, (smCostIdx37 ctx L (L.count - 1 - i) + 4)
      = ∑ j ∈ Finset.range L.count, (smCostIdx37 ctx L j + 4) :=
        Finset.sum_range_reflect (fun j ↦ smCostIdx37 ctx L j + 4) L.count
    _ = ∑ p : Fin L.count, (smCostIdx37 ctx L p + 4) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦ smCostIdx37 ctx L j + 4) L.count).symm
    _ = ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) :=
        Finset.sum_congr rfl fun p _ ↦ by unfold smCostIdx37; rw [dite_eq_left p.isLt]

public theorem small37_run {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small37 m fun c m' ↦
      Holds m' 208 (max e0 (smallEccMax35 L ctx.graph ctx.Δ)) ∧ FrameOn (smW37 n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) + 115 := by
  have cn := h.valid.count_le
  have fit := segments_fit n
  have low := low_le_seg n
  unfold small37
  refine MemSpec.bind (small74Setup_spec h c208) ?_
  rintro k1 m1 ⟨I1, rfl⟩
  refine MemSpec.mono (MemSpec.countdown (fun i m' ↦ SmInv37 ctx L m e0 i m')
    (fun i ↦ smCostIdx37 ctx L (L.count - 1 - i)) (by omega)
    (fun i m' I ↦ ⟨by have := I.le; omega, I.c176⟩) (fun i m' I ↦ smStep37 h hsq he i m' I)
    (N := L.count) (smInv37_of_smInv I1)) ?_
  · rintro c m' ⟨I, hk⟩
    refine ⟨?_, I.frame, ?_⟩
    · have := I.c208
      rwa [Nat.sub_zero, smAcc35_count] at this
    · rw [sm_sum_eq37] at hk
      omega

public theorem small37_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hsq : ctx.Δ ^ 2 ≤ n) (c208 : Holds m dir74Ans e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max e0 (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) + 115 :=
  MemSpec.mono (small37_run h hsq c208 he) fun _ _ ⟨a, f, k⟩ ↦
    ⟨a, sm37_static h f fun _ hx ↦ hx, sm37_ready rdy f fun _ hx ↦ hx, f, k⟩

public theorem small37_spec_E {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hsq : ctx.Δ ^ 2 ≤ n) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) + 115 := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have fit := segments_fit n
  have low := low_le_seg n
  have hE : ctx.E ≤ n := h.E_eq ▸ sm_E_le hc
  exact small37_spec h rdy hsq c208 (by omega)

public theorem small37_cost_le {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) :
    ∑ p : Fin L.count, (smStepCost37 ctx L p + 4) + 115 ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 cSm37 ctx L p + 108 * n + 115 := by
  have cn := h.valid.count_le
  have e1 : ∀ p : Fin L.count, smStepCost37 ctx L p + 4 =
      (if Small35 L ctx.Δ p then smPieceBound37 cSm37 ctx L p else 0) + 108 := fun p ↦ by
    unfold smStepCost37; omega
  rw [Finset.sum_congr rfl fun p _ ↦ e1 p, Finset.sum_add_distrib, ← Finset.sum_filter]
  have e2 : ∑ _p : Fin L.count, 108 = 108 * L.count := by simp [mul_comm]
  rw [e2]
  omega

public theorem sum_smPieceBound37_le_gen {n w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (Csm : ℕ) (hdn : ctx.Δ ≤ n)
    (hd9 : ctx.Δ ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smPieceBound37 Csm ctx L p ≤
      Csm * (3220 * ((24 * n * Nat.clog 2 (n + 2) / ctx.Δ) * bfsSteps74 1 n)) := by
  rcases Nat.eq_zero_or_pos ctx.Δ with h0 | hd
  · have e : Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p) = ∅ := by
      refine Finset.filter_false_of_mem fun p _ hs ↦ ?_
      have := hs.1
      rw [h0] at this
      simp at this
    rw [e, Finset.sum_empty]
    exact Nat.zero_le _
  · exact sum_smPieceBound37_le_bridge h Csm hd hdn hd9 hB

public theorem small37_spec_steps_gen {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hsq : ctx.Δ ^ 2 ≤ n) (hd9 : ctx.Δ ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ pr37SmallStepsOf cSm37 ctx.Δ n := by
  have hdn : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have hs := sum_smPieceBound37_le_gen h cSm37 hdn hd9 hB
  have hc := small37_cost_le h
  refine MemSpec.mono (small37_spec_E h rdy hsq c208) fun _ _ ⟨a, s, r, f, k⟩ ↦
    ⟨a, s, r, f, ?_⟩
  unfold pr37SmallStepsOf
  omega

public theorem small37_spec_steps {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hΔ : ctx.Δ = p37Delta n) (hsq : ctx.Δ ^ 2 ≤ n)
    (hd9 : ctx.Δ ^ 9 ≤ 24 * n * Nat.clog 2 (n + 2))
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ pr37SmallStepsOf cSm37 (p37Delta n) n := by
  have := small37_spec_steps_gen h rdy hsq hd9 hB c208
  rw [hΔ] at this ⊢
  exact this

public theorem small37_spec_main {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (main : smallFlag74 n (p37Delta n) = 0) (hΔ : ctx.Δ = p37Delta n)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small37 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW37 n) m m' ∧
      c ≤ pr37SmallStepsOf cSm37 (p37Delta n) n :=
  small37_spec_steps h rdy hΔ (hΔ ▸ p37t_main_sq_le main) (hΔ ▸ p37t_main_pow_nine_le main) hB
    c208

public theorem smW37_low_iff {n x : ℕ} (hx : x < 256) :
    smW37 n x ↔ (40 ≤ x ∧ x < 192) ∨ x = 208 := by
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  unfold smW37 smW
  omega

public theorem smW37_lt_40 {n x : ℕ} (hx : x < 40) : ¬ smW37 n x := by
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  unfold smW37 smW
  omega

public theorem small37_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)} (d : Dir31Extra m n)
    (f : FrameOn (smW37 n) m m') : Dir31Extra m' n := by
  have fit := segments_fit n
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  exact Dir31Extra.of_frameOn d f (fun i l u ↦ by unfold smW37 smW; omega) (by omega)

end BeyondImp037Small

#print axioms BeyondImp037Small.small37_eq
#print axioms BeyondImp037Small.smBody37_eq
#print axioms BeyondImp037Small.smInv37_of_smInv
#print axioms BeyondImp037Small.smStep37
#print axioms BeyondImp037Small.sm_sum_eq37
#print axioms BeyondImp037Small.small37_run
#print axioms BeyondImp037Small.small37_spec
#print axioms BeyondImp037Small.small37_spec_E
#print axioms BeyondImp037Small.small37_cost_le
#print axioms BeyondImp037Small.sum_smPieceBound37_le_gen
#print axioms BeyondImp037Small.small37_spec_steps_gen
#print axioms BeyondImp037Small.small37_spec_steps
#print axioms BeyondImp037Small.small37_spec_main
#print axioms BeyondImp037Small.smW37_low_iff
#print axioms BeyondImp037Small.smW37_lt_40
#print axioms BeyondImp037Small.small37_extra
