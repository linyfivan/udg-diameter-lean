module

public import Small74ClassesAudit
public import Small74CrossAudit
public import Static74FrameAudit
public import VcPatternAudit

namespace BaselineAudit
open UDG.Ram

section Acc

variable {n : ℕ}

@[expose] public noncomputable def smAcc (ctx : Section74Context n) (L : StaticData74 n)
    (e0 j : ℕ) : ℕ :=
  max e0 ((Finset.univ.filter fun q : Fin L.count ↦
    (q : ℕ) < j ∧ ¬ ctx.Δ ^ 2 ≤ (L.piece q).card).sup (L.pieceEccMax ctx.graph))

public theorem smAcc_zero (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ) :
    smAcc ctx L e0 0 = e0 := by
  unfold smAcc
  simp

public theorem smAcc_succ (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ)
    (p : Fin L.count) :
    smAcc ctx L e0 ((p : ℕ) + 1) =
      if ¬ ctx.Δ ^ 2 ≤ (L.piece p).card then
        max (smAcc ctx L e0 p) (L.pieceEccMax ctx.graph p)
      else smAcc ctx L e0 p := by
  unfold smAcc
  by_cases hs : ctx.Δ ^ 2 ≤ (L.piece p).card
  · rw [if_neg (not_not.mpr hs)]
    congr 2
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
      · exact h
      · obtain rfl : q = p := Fin.ext h
        exact absurd hs h2
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  · rw [if_pos hs]
    have e : (Finset.univ.filter fun q : Fin L.count ↦
          (q : ℕ) < (p : ℕ) + 1 ∧ ¬ ctx.Δ ^ 2 ≤ (L.piece q).card) =
        insert p (Finset.univ.filter fun q : Fin L.count ↦
          (q : ℕ) < p ∧ ¬ ctx.Δ ^ 2 ≤ (L.piece q).card) := by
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

public theorem smAcc_count (ctx : Section74Context n) (L : StaticData74 n) (e0 : ℕ) :
    smAcc ctx L e0 L.count = max e0 (L.smallEccMax ctx.graph ctx.Δ) := by
  unfold smAcc StaticData74.smallEccMax
  congr 2
  ext q
  simp [q.isLt]

public theorem sm_ecc_le {G : SimpleGraph (Fin n)} (hc : G.Connected) (v : Fin n) :
    StaticData74.ecc G v ≤ n := by
  unfold StaticData74.ecc
  exact Finset.sup_le fun t _ ↦ (StaticData74.dist_lt_of_connected hc v t).le

public theorem sm_pieceEccMax_le {L : StaticData74 n} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (p : Fin L.count) : L.pieceEccMax G p ≤ n := by
  unfold StaticData74.pieceEccMax
  exact Finset.sup_le fun v _ ↦ sm_ecc_le hc v

public theorem sm_E_le {L : StaticData74 n} {G : SimpleGraph (Fin n)} (hc : G.Connected) :
    L.E G ≤ n := by
  unfold StaticData74.E
  exact Finset.sup_le fun v _ ↦ sm_ecc_le hc v

public theorem smAcc_le {ctx : Section74Context n} {L : StaticData74 n} (hc : ctx.graph.Connected)
    (e0 j : ℕ) : smAcc ctx L e0 j ≤ max e0 n := by
  unfold smAcc
  exact max_le_max le_rfl (Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p)

public theorem sm_classCount_le {L : StaticData74 n} {G : SimpleGraph (Fin n)} {Δ : ℕ}
    (p : Fin L.count) (i0 : Fin L.B) : L.classCount G Δ p i0 ≤ n := by
  unfold StaticData74.classCount
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

end Acc

@[expose] public def smW (n x : ℕ) : Prop :=
  (128 ≤ x ∧ x < 192) ∨ x = 208 ∨ (segBase n 27 ≤ x ∧ x < segBase n 28)

@[expose] public def smWp (n x : ℕ) : Prop :=
  (128 ≤ x ∧ x < 176) ∨ x = 181 ∨ (segBase n 27 ≤ x ∧ x < segBase n 28)

public theorem smWp_sub {n x : ℕ} (h : smWp n x ∨ x = 208) : smW n x := by
  unfold smWp at h
  unfold smW
  omega

public theorem Holds.frameOn {w a v : ℕ} {m m' : Mem w} {W : ℕ → Prop} (hv : Holds m a v)
    (f : FrameOn W m m') (fa : a < 2 ^ w) (na : ¬ W a) : Holds m' a v := by
  rw [Holds, f.read fa na]
  exact hv

public theorem sm_static {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Static74 m0 ctx L) (f : FrameOn W m0 m)
    (sub : ∀ x, W x → smW n x) : Static74 m ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have e1 : low74Dir = 192 := rfl
  have e2 : cstackBase = 256 := rfl
  have e3 : dir74Ans = 208 := rfl
  refine h.of_frameOn (by omega) (f.mono sub) (fun i li ui ne hw ↦ ?_) (fun i li ui hw ↦ ?_)
    (fun i li ui hw ↦ ?_)
  all_goals
    unfold smW at hw
    omega

public theorem sm_ready {n : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : BfsReady74 point m0) (f : FrameOn W m0 m) (sub : ∀ x, W x → smW n x) :
    BfsReady74 point m := by
  refine h.of_frameOn (f.mono sub) fun i li ui hw ↦ ?_
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have q2 := quadratic_le_seg n
  have big : 31 * (n + 1) + 48 ≤ seg n := by nlinarith
  have st := bp74Static_eq n
  have hp : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  unfold smW at hw
  omega

public theorem sm_copy {w src dst v : ℕ} {m : Mem w} (hs : Holds m src v) (fs : src < 2 ^ w)
    (fd : dst < 2 ^ w) :
    MemSpec (copyWordCell src dst) m fun k m' ↦
      k = 4 ∧ Holds m' dst v ∧ FrameOn (fun x ↦ x = dst) m m' := by
  refine MemSpec.mono (copyWordCell_spec hs fs fd) ?_
  rintro k m' ⟨rfl, rfl⟩
  exact ⟨rfl, cellUpdate_same _ _ _, (FrameOn.refl _ m).update fd rfl⟩

@[expose] public noncomputable def smClassCount {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  if h : L.pieceBdStart p < L.B then L.classCount ctx.graph ctx.Δ p ⟨L.pieceBdStart p, h⟩
  else 0

@[expose] public noncomputable def smPieceCost {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  2000 * (L.pieceBdCount p * ((n + 1) * (Nat.clog 2 (n + 2) + 1))) + 2000 +
    (129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 + 68 * (L.piece p).card + 109) +
    250 * ((L.piece p).card * L.pieceBdCount p * (smClassCount ctx L p + (L.piece p).card) +
      (L.piece p).card + 1) + 60

@[expose] public def smPiece : Stmt :=
  .seq (copyWordCell 180 160)
  (.seq (copyWordCell 177 161)
  (.seq scProgram
  (.seq (copyWordCell 169 181)
  (.seq (copyWordCell 180 128)
  (.seq (copyWordCell 178 129)
  (.seq smallInside74
  (.seq (copyWordCell 180 151)
  (.seq (copyWordCell 178 152)
  (.seq (copyWordCell 179 153)
  (.seq (copyWordCell 181 154)
  (.seq smallCross74
  (.seq (wordOpCell .lt 156 208 155) (ccSel 156 155 208)))))))))))))

public theorem smPiece_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) {a : ℕ}
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9))
    (c208 : Holds m 208 a) (ha : a < 2 ^ wordWidth 96 n) :
    MemSpec smPiece m fun c m' ↦
      Holds m' 208 (max a (L.pieceEccMax ctx.graph p)) ∧
      FrameOn (fun x ↦ smWp n x ∨ x = 208) m m' ∧ c ≤ smPieceCost ctx L p := by
  have hv := h.valid
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have kk : (L.piece p).card * (L.piece p).card ≤ n * n := Nat.mul_le_mul kn kn
  have big : 9 * (n + 1) + n * n + 1 ≤ seg n := by nlinarith
  have hM : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty hv.rep_bd hv.rep_mem p)
  have hiB := sc_bd_le L p
  have hlt : L.pieceBdStart p < L.B := by omega
  have hi0m : (⟨L.pieceBdStart p, hlt⟩ : Fin L.B) ∈ L.pieceBd p :=
    (L.mem_pieceBd_iff hv.bd_sorted).mpr ⟨le_rfl, by simp only; omega⟩
  have hcc : smClassCount ctx L p =
      L.classCount ctx.graph ctx.Δ p ⟨L.pieceBdStart p, hlt⟩ := dif_pos hlt
  have hvn := sm_pieceEccMax_le (L := L) hc p
  have ccn := sm_classCount_le (L := L) (G := ctx.graph) (Δ := ctx.Δ) p ⟨L.pieceBdStart p, hlt⟩
  unfold smPiece

  refine MemSpec.bind (sm_copy c180 (by omega) (by omega)) ?_
  rintro k1 m1 ⟨rfl, d160, f1⟩
  refine MemSpec.bind (sm_copy (c177.frameOn f1 (by omega) (by omega)) (by omega) (by omega)) ?_
  rintro k2 m2 ⟨rfl, d161, f2⟩
  have F2 : FrameOn (smWp n) m m2 :=
    (f1.mono fun x hx ↦ by unfold smWp; omega).trans (f2.mono fun x hx ↦ by unfold smWp; omega)
  have h2 : Static74 m2 ctx L := sm_static h F2 fun x hx ↦ smWp_sub (Or.inl hx)

  refine MemSpec.bind (scProgram_spec h2 p ⟨L.pieceBdStart p, hlt⟩ rfl le_rfl (by omega)
    (d160.frameOn f2 (by omega) (by omega)) d161) ?_
  rintro k3 m3 ⟨top, rep, h169, hrep, cover, -, topLe, f3, cost3⟩
  have F3 : FrameOn (smWp n) m m3 := F2.trans (f3.mono fun x hx ↦ by unfold smWp; omega)
  have topN : top ≤ n := topLe.trans ccn

  refine MemSpec.bind (sm_copy h169 (by omega) (by omega)) ?_
  rintro k4 m4 ⟨rfl, d181, f4⟩
  have F4 : FrameOn (smWp n) m m4 := F3.trans (f4.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.bind (sm_copy (c180.frameOn F4 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k5 m5 ⟨rfl, d128, f5⟩
  have F5 : FrameOn (smWp n) m m5 := F4.trans (f5.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.bind (sm_copy (c178.frameOn F5 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k6 m6 ⟨rfl, d129, f6⟩
  have F6 : FrameOn (smWp n) m m6 := F5.trans (f6.mono fun x hx ↦ by unfold smWp; omega)
  have h6 : Static74 m6 ctx L := sm_static h F6 fun x hx ↦ smWp_sub (Or.inl hx)

  refine MemSpec.bind (smallInside74_static h6 (d128.frameOn f6 (by omega) (by omega)) d129
    (by omega) (by omega)) ?_
  rintro k7 m7 ⟨blk, f7, cost7⟩
  have F7 : FrameOn (smWp n) m m7 := F6.trans (f7.mono fun x hx ↦ by unfold smWp; omega)

  refine MemSpec.bind (sm_copy (c180.frameOn F7 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k8 m8 ⟨rfl, d151, f8⟩
  have F8 : FrameOn (smWp n) m m8 := F7.trans (f8.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.bind (sm_copy (c178.frameOn F8 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k9 m9 ⟨rfl, d152, f9⟩
  have F9 : FrameOn (smWp n) m m9 := F8.trans (f9.mono fun x hx ↦ by unfold smWp; omega)
  refine MemSpec.bind (sm_copy (c179.frameOn F9 (by omega) (by unfold smWp; omega))
    (by omega) (by omega)) ?_
  rintro k10 m10 ⟨rfl, d153, f10⟩
  have F10 : FrameOn (smWp n) m m10 := F9.trans (f10.mono fun x hx ↦ by unfold smWp; omega)
  have d181' : Holds m10 181 top :=
    (((((d181.frameOn f5 (by omega) (by omega)).frameOn f6 (by omega) (by omega)).frameOn f7
      (by omega) (by omega)).frameOn f8 (by omega) (by omega)).frameOn f9 (by omega)
      (by omega)).frameOn f10 (by omega) (by omega)
  refine MemSpec.bind (sm_copy d181' (by omega) (by omega)) ?_
  rintro k11 m11 ⟨rfl, d154, f11⟩
  have F11 : FrameOn (smWp n) m m11 := F10.trans (f11.mono fun x hx ↦ by unfold smWp; omega)
  have h11 : Static74 m11 ctx L := sm_static h F11 fun x hx ↦ smWp_sub (Or.inl hx)
  have blk' : ∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
      Holds m11 (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
        (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb)) := by
    intro a b ha hb
    have r := cc_row_lt ha hb
    exact (((((blk a b ha hb).frameOn f8 (by omega) (by omega)).frameOn f9 (by omega)
      (by omega)).frameOn f10 (by omega) (by omega)).frameOn f11 (by omega) (by omega))
  have rep' : ∀ c : Fin top, Holds m11 (segBase n 27 + 8 * n + 9 + c) (rep c) := by
    intro c
    have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
    exact ((((((((hrep c).frameOn f4 (by omega) (by omega)).frameOn f5 (by omega)
      (by omega)).frameOn f6 (by omega) (by omega)).frameOn f7 (by omega) (by omega)).frameOn
      f8 (by omega) (by omega)).frameOn f9 (by omega) (by omega)).frameOn f10 (by omega)
      (by omega)).frameOn f11 (by omega) (by omega)

  refine MemSpec.bind (smallCross74_ecc (rep := rep) h11
    ((((d151.frameOn f9 (by omega) (by omega)).frameOn f10 (by omega) (by omega)).frameOn f11
      (by omega) (by omega)))
    (((d152.frameOn f10 (by omega) (by omega)).frameOn f11 (by omega) (by omega)))
    (d153.frameOn f11 (by omega) (by omega)) d154 blk' rep' (by omega) (by omega) (by omega)
    (by omega) hi0m cover) ?_
  rintro k12 m12 ⟨h155, f12, cost12⟩
  have F12 : FrameOn (smWp n) m m12 := F11.trans (f12.mono fun x hx ↦ by unfold smWp; omega)
  have h208 : Holds m12 208 a := c208.frameOn F12 (by omega) (by unfold smWp; omega)

  mstep wordOpCell_spec (op := .lt) (dst := 156) h208 h155
    (evalWordBinary_lt_ofNat (w := wordWidth 96 n) (a := a) (b := L.pieceEccMax ctx.graph p)
      ha (by omega))
  refine MemSpec.mono (ccSel_spec (b := decide (a < L.pieceEccMax ctx.graph p))
    (cellUpdate_same _ _ _) (by vr_read h155) (by vr_read h208)) ?_
  rintro k14 m14 ⟨rfl, hk14⟩
  have F12' : FrameOn (fun x ↦ smWp n x ∨ x = 208) m m12 := F12.mono fun x hx ↦ Or.inl hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Holds, cellUpdate_same]
    refine holds_word_congr ?_
    rcases lt_or_ge a (L.pieceEccMax ctx.graph p) with hav | hav
    · rw [if_pos (decide_eq_true hav)]
      exact (max_eq_right hav.le).symm
    · rw [if_neg (by simpa using hav)]
      exact (max_eq_left hav).symm
  · exact (F12'.update (by omega) (Or.inl (by unfold smWp; omega))).update (by omega)
      (Or.inr rfl)
  · have mono : (L.piece p).card * L.pieceBdCount p * (top + (L.piece p).card) ≤
        (L.piece p).card * L.pieceBdCount p *
          (L.classCount ctx.graph ctx.Δ p ⟨L.pieceBdStart p, hlt⟩ + (L.piece p).card) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold smPieceCost
    rw [hcc]
    omega

@[expose] public def smTest : Stmt :=
  .seq (bumpCell 184 183 180 1)
  (.seq (derefWordCell 184 0 185)
  (.seq (halveCell 186 185)
  (.seq (bumpCell 186 186 186 1) (wordOpCell .eq 187 185 186))))

public theorem smTest_spec {w FB j f : ℕ} {m : Mem w} (fits : 256 ≤ 2 ^ w)
    (addr : FB + j < 2 ^ w) (lo : 188 ≤ FB + j) (hf : f ≤ 3)
    (c183 : Holds m 183 FB) (c180 : Holds m 180 j) (cf : Holds m (FB + j) f) :
    MemSpec smTest m fun k m' ↦
      (∃ b : Bool, m' (BitVec.ofNat w 187) = some (.word (bitWord w b)) ∧
        (b = true ↔ f % 2 = 0)) ∧
      FrameOn (fun x ↦ 184 ≤ x ∧ x < 188) m m' ∧ k = 36 := by
  unfold smTest
  mstep bumpCell_spec (mult := 1) c183 c180
  mstep derefWordCell_spec (by cell_read) (by vr_read cf)
  mstep halveCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mlast wordOpCell_spec (op := .eq) (by cell_read) (by cell_read)
    (evalWordBinary_eq_ofNat (w := w) (a := f) (b := f / 2 + 1 * (f / 2)) (by omega) (by omega))
  refine ⟨⟨_, cellUpdate_same _ _ _, by simp only [decide_eq_true_eq]; omega⟩, by vr_frame,
    by omega⟩

@[expose] public def smBody : Stmt :=
  .seq smTest
  (.seq (iteCell 187 skipStmt smPiece)
  (.seq (addConstCell 180 180 1) (subConstCell 176 176 1)))

@[expose] public noncomputable def smStepCost {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  (if ¬ ctx.Δ ^ 2 ≤ (L.piece p).card then smPieceCost ctx L p else 0) + 60

@[expose] public noncomputable def smCostIdx {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) : ℕ :=
  if h : j < L.count then smStepCost ctx L ⟨j, h⟩ else 0

public structure SmInv {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m0 : Mem (wordWidth 96 n)) (e0 i : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  le : i ≤ L.count
  c176 : Holds m 176 i
  c180 : Holds m 180 (L.count - i)
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c183 : Holds m 183 (regionBase n .staticData + 12 * (n + 1) + 16)
  c208 : Holds m 208 (smAcc ctx L e0 (L.count - i))
  frame : FrameOn (smW n) m0 m

public theorem smStep {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m0 : Mem (wordWidth 96 n)} {e0 : ℕ} (h0 : Static74 m0 ctx L)
    (he : e0 < 2 ^ wordWidth 96 n) (i : ℕ) (m : Mem (wordWidth 96 n))
    (I : SmInv ctx L m0 e0 (i + 1) m) :
    MemSpec smBody m fun k m' ↦
      SmInv ctx L m0 e0 i m' ∧ k ≤ smCostIdx ctx L (L.count - 1 - i) := by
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
  have hflag : Holds m (regionBase n .staticData + 12 * (n + 1) + 16 + (L.count - (i + 1)))
      (L.pieceFlags ctx p) := by
    have := h.pFlags p
    rwa [show regionBase n .staticData + stVec n 12 + (p : ℕ) =
      regionBase n .staticData + 12 * (n + 1) + 16 + (L.count - (i + 1)) by
        unfold stVec; omega] at this
  have hf3 : L.pieceFlags ctx p ≤ 3 := by
    unfold StaticData74.pieceFlags
    split_ifs <;> omega
  have hsmall := Static74.small_iff (L := L) ctx p
  have hacc := smAcc_le (L := L) hc e0 (L.count - (i + 1))
  have hacc_lt : smAcc ctx L e0 (L.count - (i + 1)) < 2 ^ wordWidth 96 n := by
    have : max e0 n < 2 ^ wordWidth 96 n := max_lt he (by omega)
    omega
  unfold smBody
  refine MemSpec.bind (smTest_spec (by omega) (by omega) (by omega) hf3 I.c183 I.c180 hflag) ?_
  rintro k1 m1 ⟨⟨b, cell187, hb⟩, f1, rfl⟩
  have F1 : FrameOn (smW n) m0 m1 := I.frame.trans (f1.mono fun x hx ↦ by unfold smW; omega)
  have h1 : Static74 m1 ctx L := sm_static h0 F1 fun x hx ↦ hx
  have c180 : Holds m1 180 p := by
    rw [hp]
    exact I.c180.frameOn f1 (by omega) (by omega)
  have c177 := I.c177.frameOn f1 (by omega) (by omega)
  have c178 := I.c178.frameOn f1 (by omega) (by omega)
  have c179 := I.c179.frameOn f1 (by omega) (by omega)
  have c208 := I.c208.frameOn f1 (by omega) (by omega)
  have ci : L.count - (i + 1) = L.count - (i + 1) := rfl
  refine MemSpec.bind (Q₁ := fun k m' ↦ Holds m' 208 (smAcc ctx L e0 (L.count - i)) ∧
      FrameOn (fun x ↦ smWp n x ∨ x = 208) m1 m' ∧
      k ≤ (if ¬ ctx.Δ ^ 2 ≤ (L.piece p).card then smPieceCost ctx L p else 0) + 5) ?_ ?_
  · cases b
    · have hs : ctx.Δ ^ 2 ≤ (L.piece p).card := by
        by_contra hs
        exact absurd (hb.mpr (hsmall.mpr hs)) (by decide)
      refine MemSpec.iteCell_zero (by rw [cell187]; rfl) (MemSpec.mono (skipStmt_spec m1) ?_)
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨?_, FrameOn.refl _ _, by split_ifs <;> omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc_succ, if_neg (not_not.mpr hs), hp]
      exact c208
    · have hs : ¬ ctx.Δ ^ 2 ≤ (L.piece p).card := hsmall.mp (hb.mp rfl)
      refine MemSpec.iteCell_nonzero cell187 (one_ne_zero_bitvec (by omega))
        (MemSpec.mono (smPiece_spec h1 p c180 c177 c178 c179 c208 hacc_lt) ?_)
      rintro k m' ⟨h208, f, hk⟩
      refine ⟨?_, f, by rw [if_pos hs]; omega⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc_succ, if_pos hs, hp]
      exact h208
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
    have hci : smCostIdx ctx L (L.count - 1 - i) = smStepCost ctx L p := by
      unfold smCostIdx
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
      unfold smStepCost
      omega

@[expose] public def small74Setup : Stmt :=
  .seq (copyWordCell dir74Pieces 176)
  (.seq (storeConstCell 0 177)
  (.seq (bumpCell 177 177 dir74Seg 27)
  (.seq (addConstCell 182 dir74N 1)
  (.seq (bumpCell 178 177 182 9)
  (.seq (bumpCell 179 177 182 8)
  (.seq (addConstCell 179 179 1)
  (.seq (bumpCell 183 (dir74Base .staticData) 182 12)
  (.seq (addConstCell 183 183 16) (storeConstCell 0 180)))))))))

@[expose] public def small74 : Stmt := .seq small74Setup (whileCell 176 smBody)

public theorem sm_sum_eq {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ i ∈ Finset.range L.count, (smCostIdx ctx L (L.count - 1 - i) + 4) =
      ∑ p : Fin L.count, (smStepCost ctx L p + 4) :=
  calc ∑ i ∈ Finset.range L.count, (smCostIdx ctx L (L.count - 1 - i) + 4)
      = ∑ j ∈ Finset.range L.count, (smCostIdx ctx L j + 4) :=
        Finset.sum_range_reflect (fun j ↦ smCostIdx ctx L j + 4) L.count
    _ = ∑ p : Fin L.count, (smCostIdx ctx L p + 4) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦ smCostIdx ctx L j + 4) L.count).symm
    _ = ∑ p : Fin L.count, (smStepCost ctx L p + 4) :=
        Finset.sum_congr rfl fun p _ ↦ by unfold smCostIdx; rw [dif_pos p.isLt]

public theorem small74Setup_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (c208 : Holds m 208 e0) :
    MemSpec small74Setup m fun c m' ↦ SmInv ctx L m e0 L.count m' ∧ c = 112 := by
  have hv := h.valid
  have cn := hv.count_le
  have fit := segments_fit n
  have low := low_le_seg n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have hN : dir74N = 193 := rfl
  have hSg : dir74Seg = 195 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hP : dir74Pieces = 204 := rfl
  obtain ⟨dN, -, dSg, -, dB⟩ := h.dirs.dir
  have dS := dB .staticData
  have dP := h.dirs.pieces
  unfold small74Setup
  mstep copyWordCell_spec dP
  mstep storeConstCell_spec
  mstep bumpCell_spec (mult := 27) (by vr_read) (by vr_read dSg)
  mstep addConstCell_spec (by vr_read dN)
  mstep bumpCell_spec (mult := 9) (by vr_read) (by vr_read)
  mstep bumpCell_spec (mult := 8) (by vr_read) (by vr_read)
  mstep addConstCell_spec (by vr_read)
  mstep bumpCell_spec (mult := 12) (by vr_read dS) (by vr_read)
  mstep addConstCell_spec (by vr_read)
  mlast storeConstCell_spec
  refine ⟨⟨le_rfl, by vr_read, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, ?_, ?_⟩,
    by omega⟩
  · rw [Nat.sub_self, smAcc_zero]
    vr_read c208
  · refine FrameOn.mono (W := fun x ↦ 128 ≤ x ∧ x < 192) ?_ (fun x hx ↦ by unfold smW; omega)
    vr_frame

public theorem small74_run {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (c208 : Holds m 208 e0)
    (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small74 m fun c m' ↦
      Holds m' 208 (max e0 (L.smallEccMax ctx.graph ctx.Δ)) ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost ctx L p + 4) + 115 := by
  have cn := h.valid.count_le
  have fit := segments_fit n
  have low := low_le_seg n
  unfold small74
  refine MemSpec.bind (small74Setup_spec h c208) ?_
  rintro k1 m1 ⟨I1, rfl⟩
  refine MemSpec.mono (MemSpec.countdown (fun i m' ↦ SmInv ctx L m e0 i m')
    (fun i ↦ smCostIdx ctx L (L.count - 1 - i)) (by omega)
    (fun i m' I ↦ ⟨by have := I.le; omega, I.c176⟩) (fun i m' I ↦ smStep h he i m' I)
    (N := L.count) I1) ?_
  · rintro c m' ⟨I, hk⟩
    refine ⟨?_, I.frame, ?_⟩
    · have := I.c208
      rwa [Nat.sub_zero, smAcc_count] at this
    · rw [sm_sum_eq] at hk
      omega

public theorem small74_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (c208 : Holds m dir74Ans e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small74 m fun c m' ↦
      Holds m' dir74Ans (max e0 (L.smallEccMax ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost ctx L p + 4) + 115 :=
  MemSpec.mono (small74_run h c208 he) fun _ _ ⟨a, f, k⟩ ↦
    ⟨a, sm_static h f fun _ hx ↦ hx, sm_ready rdy f fun _ hx ↦ hx, f, k⟩

public theorem small74_spec_E {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (c208 : Holds m dir74Ans ctx.E) :
    MemSpec small74 m fun c m' ↦
      Holds m' dir74Ans (max ctx.E (L.smallEccMax ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ ∑ p : Fin L.count, (smStepCost ctx L p + 4) + 115 := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have fit := segments_fit n
  have low := low_le_seg n
  have hE : ctx.E ≤ n := h.E_eq ▸ sm_E_le hc
  exact small74_spec h rdy c208 (by omega)

public theorem sm_cost_arith {k mB n ℓ cc : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hl : 1 ≤ ℓ) :
    2000 * (mB * ((n + 1) * (ℓ + 1))) + 2000 +
      (129 * k ^ 3 + 103 * k ^ 2 + 68 * k + 109) +
      250 * (k * mB * (cc + k) + k + 1) + 60 ≤
    smallPieceCost 10000 k mB n ℓ cc := by
  have k2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have k1 : k ≤ k ^ 3 := by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by norm_num)
  have nl : (n + 1) * (ℓ + 1) ≤ 4 * (n * ℓ) := by nlinarith
  have A : mB * ((n + 1) * (ℓ + 1)) ≤ 4 * (mB * n * ℓ) :=
    calc mB * ((n + 1) * (ℓ + 1)) ≤ mB * (4 * (n * ℓ)) := Nat.mul_le_mul_left _ nl
      _ = 4 * (mB * n * ℓ) := by ring
  have E : smallPieceCost 10000 k mB n ℓ cc =
      10000 * k ^ 3 + 10000 * (mB * n * ℓ) + 10000 * (k * mB * (cc + k)) := by
    unfold smallPieceCost; ring
  rw [E]
  omega

public theorem smPieceCost_le {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) :
    smPieceCost ctx L p ≤ smallPieceCost 10000 (L.piece p).card (L.pieceBd p).card n
      (Nat.clog 2 (n + 2)) (smClassCount ctx L p) := by
  have hv := h.valid
  have hM : 1 ≤ (L.pieceBd p).card :=
    Finset.card_pos.mpr (L.pieceBd_nonempty hv.rep_bd hv.rep_mem p)
  have hMk : (L.pieceBd p).card ≤ (L.piece p).card := L.card_pieceBd_le hv.bd_inj p
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  have hl : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  unfold smPieceCost
  exact sm_cost_arith (by omega) (by omega) hl

public theorem smClassCount_le_vc {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) :
    smClassCount ctx L p ≤ ((L.pieceBd p).card * (4 * ctx.Δ + 1) + 1) ^ 4 := by
  classical
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  have hv := h.valid
  have hiB := sc_bd_le L p
  have hM : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty hv.rep_bd hv.rep_mem p)
  have hlt : L.pieceBdStart p < L.B := by omega
  have hi0 : (⟨L.pieceBdStart p, hlt⟩ : Fin L.B) ∈ L.pieceBd p :=
    (L.mem_pieceBd_iff hv.bd_sorted).mpr ⟨le_rfl, by simp only; omega⟩
  rw [show smClassCount ctx L p =
    L.classCount ctx.graph ctx.Δ p ⟨L.pieceBdStart p, hlt⟩ from dif_pos hlt]
  have vc := unitThreshold_boundaryPattern_card_le ctx.point
    (fun j ↦ L.bdAt ((L.pieceBd p).equivFin.symm j)) (L.bdAt ⟨L.pieceBdStart p, hlt⟩) ctx.Δ
    (Finset.univ.filter fun t : Fin n ↦ L.pieceOf t ≠ p)
    (fun t _ i ↦ hc.preconnected _ _)
    (fun t _ i ↦ by
      have a1 := L.bd_dist_le hc hclose hi0 ((L.pieceBd p).equivFin.symm i).2 t
      have a2 := L.bd_dist_le hc hclose ((L.pieceBd p).equivFin.symm i).2 hi0 t
      show |((ctx.graph.dist (L.bdAt ((L.pieceBd p).equivFin.symm i)) t : ℕ) : ℤ) -
        ((ctx.graph.dist (L.bdAt ⟨L.pieceBdStart p, hlt⟩) t : ℕ) : ℤ)| ≤ 2 * (ctx.Δ : ℤ)
      rw [abs_le]
      constructor <;> omega)
  unfold StaticData74.classCount
  refine (Finset.card_le_card ?_).trans ((Finset.card_image_le
    (f := fun (P : Fin (L.pieceBd p).card → ℤ) (i : L.pieceBd p) ↦
      (P ((L.pieceBd p).equivFin i) + 2 * (ctx.Δ : ℤ)).toNat)).trans vc)
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
  funext i
  have a := L.classKey_add hc hclose hi0 i.2 t
  have key : ((ctx.graph.dist (L.bdAt i) t : ℕ) : ℤ) -
      ((ctx.graph.dist (L.bdAt ⟨L.pieceBdStart p, hlt⟩) t : ℕ) : ℤ) + 2 * (ctx.Δ : ℤ) =
      ((L.classKey ctx.graph ctx.Δ ⟨L.pieceBdStart p, hlt⟩ i t : ℕ) : ℤ) := by
    omega
  show (((ctx.graph.dist (L.bdAt ((L.pieceBd p).equivFin.symm ((L.pieceBd p).equivFin i))) t :
      ℕ) : ℤ) - ((ctx.graph.dist (L.bdAt ⟨L.pieceBdStart p, hlt⟩) t : ℕ) : ℤ) +
      2 * (ctx.Δ : ℤ)).toNat = _
  rw [Equiv.symm_apply_apply, key]
  simp

public theorem small74_cost_le {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) :
    ∑ p : Fin L.count, (smStepCost ctx L p + 4) + 115 ≤
      10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 14 * n) +
        64 * n + 115 := by
  have hv := h.valid
  have cn := hv.count_le
  have hsum := L.sum_smallPieceCost_le hv.bd_inj hv.rep_bd hv.rep_mem (c := 10000)
    (ℓ := Nat.clog 2 (n + 2)) (Δ := ctx.Δ) (smClassCount ctx L)
    (fun p _ ↦ smClassCount_le_vc h p)
  have e1 : ∀ p : Fin L.count, smStepCost ctx L p + 4 =
      (if ¬ ctx.Δ ^ 2 ≤ (L.piece p).card then smPieceCost ctx L p else 0) + 64 := fun p ↦ by
    unfold smStepCost; omega
  rw [Finset.sum_congr rfl fun p _ ↦ e1 p, Finset.sum_add_distrib, ← Finset.sum_filter]
  have e2 : ∑ _p : Fin L.count, 64 = 64 * L.count := by simp [mul_comm]
  have le : ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ ctx.Δ ^ 2 ≤ (L.piece p).card),
        smPieceCost ctx L p ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ ctx.Δ ^ 2 ≤ (L.piece p).card),
        smallPieceCost 10000 (L.piece p).card (L.pieceBd p).card n (Nat.clog 2 (n + 2))
          (smClassCount ctx L p) :=
    Finset.sum_le_sum fun p _ ↦ smPieceCost_le h p
  rw [e2]
  omega

public theorem small74_spec_bound {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {e0 : ℕ} (h : Static74 m ctx L) (rdy : BfsReady74 ctx.point m)
    (c208 : Holds m dir74Ans e0) (he : e0 < 2 ^ wordWidth 96 n) :
    MemSpec small74 m fun c m' ↦
      Holds m' dir74Ans (max e0 (L.smallEccMax ctx.graph ctx.Δ)) ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (smW n) m m' ∧
      c ≤ 10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 14 * n) +
        64 * n + 115 :=
  MemSpec.mono (small74_spec h rdy c208 he) fun _ _ ⟨a, s, r, f, k⟩ ↦
    ⟨a, s, r, f, k.trans (small74_cost_le h)⟩

#print axioms smAcc_zero
#print axioms smAcc_succ
#print axioms smAcc_count
#print axioms sm_ecc_le
#print axioms sm_pieceEccMax_le
#print axioms sm_E_le
#print axioms smAcc_le
#print axioms sm_classCount_le
#print axioms smWp_sub
#print axioms Holds.frameOn
#print axioms sm_static
#print axioms sm_ready
#print axioms sm_copy
#print axioms smPiece_spec
#print axioms smTest_spec
#print axioms smStep
#print axioms sm_sum_eq
#print axioms small74Setup_spec
#print axioms small74_run
#print axioms small74_spec
#print axioms small74_spec_E
#print axioms sm_cost_arith
#print axioms smPieceCost_le
#print axioms smClassCount_le_vc
#print axioms small74_cost_le
#print axioms small74_spec_bound

end BaselineAudit
