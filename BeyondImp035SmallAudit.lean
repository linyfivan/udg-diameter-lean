module

public import BeyondImp035FlagsAudit
public import Main74PrefixAudit

namespace BeyondImp035Small

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035Flags

section Acc

variable {n : ℕ}

@[expose] public noncomputable def smAcc35 (ctx : Section74Context n) (L : StaticData74 n)
    (e0 j : ℕ) : ℕ :=
  max e0 ((Finset.univ.filter fun q : Fin L.count ↦
    (q : ℕ) < j ∧ Small35 L ctx.Δ q).sup (L.pieceEccMax ctx.graph))

public theorem smAcc35_zero (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ) :
    smAcc35 ctx L e0 0 = e0 := by
  unfold smAcc35
  simp

public theorem smAcc35_succ (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ)
    (p : Fin L.count) :
    smAcc35 ctx L e0 ((p : ℕ) + 1) =
      if Small35 L ctx.Δ p then
        max (smAcc35 ctx L e0 p) (L.pieceEccMax ctx.graph p)
      else smAcc35 ctx L e0 p := by
  unfold smAcc35
  by_cases hs : Small35 L ctx.Δ p
  · rw [if_pos hs]
    have e : (Finset.univ.filter fun q : Fin L.count ↦
          (q : ℕ) < (p : ℕ) + 1 ∧ Small35 L ctx.Δ q) =
        insert p (Finset.univ.filter fun q : Fin L.count ↦
          (q : ℕ) < p ∧ Small35 L ctx.Δ q) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.lt_succ_self _, hs⟩
        · exact ⟨by omega, h2⟩
    rw [e, Finset.sup_insert]
    show max e0 (max (L.pieceEccMax ctx.graph p) _) = _
    rw [max_comm (L.pieceEccMax ctx.graph p), max_assoc]
  · rw [if_neg hs]
    congr 2
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact h
      · obtain rfl : q = p := Fin.ext h
        exact absurd h2 hs
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

public theorem smAcc35_count (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ) :
    smAcc35 ctx L e0 L.count = max e0 (smallEccMax35 L ctx.graph ctx.Δ) := by
  unfold smAcc35 smallEccMax35
  congr 2
  ext q
  simp

public theorem smAcc35_le {ctx : Section74Context n} {L : StaticData74 n}
    (hc : ctx.graph.Connected) (e0 j : ℕ) : smAcc35 ctx L e0 j ≤ max e0 n := by
  unfold smAcc35
  exact max_le_max le_rfl (Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p)

end Acc

@[expose] public def smBody35 : Stmt :=
  .seq smTest35
  (.seq (iteCell 187 skipStmt smPiece)
  (.seq (addConstCell 180 180 1) (subConstCell 176 176 1)))

@[expose] public def small35 : Stmt := .seq small74Setup (whileCell 176 smBody35)

@[expose] public noncomputable def smStepCost35 {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  (if Small35 L ctx.Δ p then smPieceCost ctx L p else 0) + 104

@[expose] public noncomputable def smCostIdx35 {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) : ℕ :=
  if h : j < L.count then smStepCost35 ctx L ⟨j, h⟩ else 0

public structure SmInv35 {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m0 : Mem (wordWidth 96 n)) (e0 i : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  le : i ≤ L.count
  c176 : Holds m 176 i
  c180 : Holds m 180 (L.count - i)
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c183 : Holds m 183 (regionBase n .staticData + 12 * (n + 1) + 16)
  c208 : Holds m 208 (smAcc35 ctx L e0 (L.count - i))
  frame : FrameOn (smW n) m0 m

public theorem smInv35_of_smInv {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {e0 : ℕ} (I : SmInv ctx L m0 e0 L.count m) :
    SmInv35 ctx L m0 e0 L.count m := by
  refine ⟨I.le, I.c176, I.c180, I.c177, I.c178, I.c179, I.c183, ?_, I.frame⟩
  have := I.c208
  rw [Nat.sub_self, smAcc_zero] at this
  rw [Nat.sub_self, smAcc35_zero]
  exact this

public theorem smStep35 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 : Mem (wordWidth 96 n)} {e0 : ℕ} (h0 : Static74 m0 ctx L) (hΔ : ctx.Δ ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (i : ℕ) (m : Mem (wordWidth 96 n))
    (I : SmInv35 ctx L m0 e0 (i + 1) m) :
    MemSpec smBody35 m fun k m' ↦
      SmInv35 ctx L m0 e0 i m' ∧ k ≤ smCostIdx35 ctx L (L.count - 1 - i) := by
  have h : Static74 m ctx L := sm_static h0 I.frame fun x hx ↦ hx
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
  unfold smBody35
  refine MemSpec.bind (smTest35_spec h hΔ p I.c183 c180m) ?_
  rintro k1 m1 ⟨cell187, f1, rfl⟩
  have F1 : FrameOn (smW n) m0 m1 := I.frame.trans (f1.mono fun x hx ↦ by unfold smW; omega)
  have h1 : Static74 m1 ctx L := sm_static h0 F1 fun x hx ↦ hx
  have c180 : Holds m1 180 p := c180m.frameOn f1 (by omega) (by omega)
  have c177 := I.c177.frameOn f1 (by omega) (by omega)
  have c178 := I.c178.frameOn f1 (by omega) (by omega)
  have c179 := I.c179.frameOn f1 (by omega) (by omega)
  have c208 := I.c208.frameOn f1 (by omega) (by omega)
  refine MemSpec.bind (Q₁ := fun k m' ↦ Holds m' 208 (smAcc35 ctx L e0 (L.count - i)) ∧
      FrameOn (fun x ↦ smWp n x ∨ x = 208) m1 m' ∧
      k ≤ (if Small35 L ctx.Δ p then smPieceCost ctx L p else 0) + 5) ?_ ?_
  · by_cases hs : Small35 L ctx.Δ p
    · rw [if_pos hs] at cell187
      refine MemSpec.iteCell_nonzero cell187 (ofNat_word_ne_zero (by norm_num) (by omega))
        (MemSpec.mono (smPiece_spec h1 p c180 c177 c178 c179 c208 hacc_lt) ?_)
      rintro k m' ⟨h208, f, hk⟩
      refine ⟨?_, f, by rw [if_pos hs]; omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, if_pos hs, hp]
      exact h208
    · rw [if_neg hs] at cell187
      refine MemSpec.iteCell_zero (by rw [cell187]; rfl) (MemSpec.mono (skipStmt_spec m1) ?_)
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨?_, FrameOn.refl _ _, by split_ifs; omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, if_neg hs, hp]
      exact c208
  · rintro k2 m2 ⟨h208, f2, hk2⟩
    have F2 : FrameOn (fun x ↦ (184 ≤ x ∧ x < 188) ∨ smWp n x ∨ x = 208) m m2 :=
      (f1.mono fun x hx ↦ Or.inl hx).trans (f2.mono fun x hx ↦ Or.inr hx)
    have j180 : Holds m2 180 (L.count - (i + 1)) :=
      I.c180.frameOn F2 (by omega) (by unfold smWp; omega)
    have j176 : Holds m2 176 (i + 1) := I.c176.frameOn F2 (by omega) (by unfold smWp; omega)
    have j177 := I.c177.frameOn F2 (by omega) (by unfold smWp; omega)
    have j178 := I.c178.frameOn F2 (by omega) (by unfold smWp; omega)
    have j179 := I.c179.frameOn F2 (by omega) (by unfold smWp; omega)
    have j183 := I.c183.frameOn F2 (by omega) (by unfold smWp; omega)
    have Fm : FrameOn (smW n) m0 m2 := I.frame.trans (F2.mono fun x hx ↦ by
      rcases hx with hx | hx
      · unfold smW; omega
      · exact smWp_sub hx)
    have hci : smCostIdx35 ctx L (L.count - 1 - i) = smStepCost35 ctx L p := by
      unfold smCostIdx35
      rw [dif_pos (by omega)]
      congr 1
      exact Fin.ext (by simp only; omega)
    mstep addConstCell_spec j180
    mlast subConstCell_spec (by vr_read j176)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read j177, by vr_read j178, by vr_read j179,
      by vr_read j183, by vr_read h208, ?_⟩, ?_⟩
    · exact (Fm.update (by omega) (by unfold smW; omega)).update (by omega)
        (by unfold smW; omega)
    · rw [hci]
      unfold smStepCost35
      omega

public theorem sm_sum_eq35 {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ i ∈ Finset.range L.count, (smCostIdx35 ctx L (L.count - 1 - i) + 4) =
      ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) :=
  calc ∑ i ∈ Finset.range L.count, (smCostIdx35 ctx L (L.count - 1 - i) + 4)
      = ∑ j ∈ Finset.range L.count, (smCostIdx35 ctx L j + 4) :=
        Finset.sum_range_reflect (fun j ↦ smCostIdx35 ctx L j + 4) L.count
    _ = ∑ p : Fin L.count, (smCostIdx35 ctx L p + 4) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦ smCostIdx35 ctx L j + 4) L.count).symm
    _ = ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) :=
        Finset.sum_congr rfl fun p _ ↦ by unfold smCostIdx35; rw [dif_pos p.isLt]

public theorem small35_run {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (hΔ : ctx.Δ ≤ n)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small35 m fun c m' ↦
      Holds m' 208 (max e0 (smallEccMax35 L ctx.graph ctx.Δ)) ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) + 115 := by
  have cn := h.valid.count_le
  have fit := segments_fit n
  have low := low_le_seg n
  unfold small35
  refine MemSpec.bind (small74Setup_spec h c208) ?_
  rintro k1 m1 ⟨I1, rfl⟩
  refine MemSpec.mono (MemSpec.countdown (fun i m' ↦ SmInv35 ctx L m e0 i m')
    (fun i ↦ smCostIdx35 ctx L (L.count - 1 - i)) (by omega)
    (fun i m' I ↦ ⟨by have := I.le; omega, I.c176⟩) (fun i m' I ↦ smStep35 h hΔ he i m' I)
    (N := L.count) (smInv35_of_smInv I1)) ?_
  · rintro c m' ⟨I, hk⟩
    refine ⟨?_, I.frame, ?_⟩
    · have := I.c208
      rwa [Nat.sub_zero, smAcc35_count] at this
    · rw [sm_sum_eq35] at hk
      omega

public theorem small35_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hΔ : ctx.Δ ≤ n) (c208 : Holds m dir74Ans e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max e0 (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) + 115 :=
  MemSpec.mono (small35_run h hΔ c208 he) fun _ _ ⟨a, f, k⟩ ↦
    ⟨a, sm_static h f fun _ hx ↦ hx, sm_ready rdy f fun _ hx ↦ hx, f, k⟩

public theorem small35_spec_E {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (hΔ : ctx.Δ ≤ n) (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small35 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (smallEccMax35 L ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost35 ctx L p + 4) + 115 := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have fit := segments_fit n
  have low := low_le_seg n
  have hE : ctx.E ≤ n := h.E_eq ▸ sm_E_le hc
  exact small35_spec h rdy hΔ c208 (by omega)

@[expose] public def main35Body : Stmt :=
  .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small35 sampler74Prologue))

@[expose] public def main35Dict : Stmt :=
  .seq (geomDictProg74 128) (iteCell dir74Small main35Body (allPairs74 bfs74))

@[expose] public def main35Geom : Stmt :=
  .seq (geomKeys74 128) (iteCell dir74Disc main35Dict .retInf)

public theorem main35Body_eq : main35Body =
    .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small35 sampler74Prologue)) ∧
    main74Body =
    .seq produce74 (.seq (copyWordCell dir74E dir74Ans) (.seq small74 sampler74Prologue)) :=
  ⟨rfl, rfl⟩

public theorem main35_ans_le {w n : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) :
    max ctx.E (smallEccMax35 L ctx.graph ctx.Δ) ≤ n ∧
      max ctx.E (max (smallEccMax35 L ctx.graph ctx.Δ) (largeEccMax35 ctx L)) ≤ n := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have hE : ctx.E ≤ n := h.E_eq ▸ sm_E_le hc
  have hS : smallEccMax35 L ctx.graph ctx.Δ ≤ n := by
    unfold smallEccMax35
    exact Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p
  have hL : largeEccMax35 ctx L ≤ n := by
    unfold largeEccMax35
    exact Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p
  exact ⟨max_le hE hS, max_le hE (max_le hS hL)⟩

end BeyondImp035Small

#print axioms BeyondImp035Small.smAcc35_zero
#print axioms BeyondImp035Small.smAcc35_succ
#print axioms BeyondImp035Small.smAcc35_count
#print axioms BeyondImp035Small.smAcc35_le
#print axioms BeyondImp035Small.smInv35_of_smInv
#print axioms BeyondImp035Small.smStep35
#print axioms BeyondImp035Small.sm_sum_eq35
#print axioms BeyondImp035Small.small35_run
#print axioms BeyondImp035Small.small35_spec
#print axioms BeyondImp035Small.small35_spec_E
#print axioms BeyondImp035Small.main35Body_eq
#print axioms BeyondImp035Small.main35_ans_le
